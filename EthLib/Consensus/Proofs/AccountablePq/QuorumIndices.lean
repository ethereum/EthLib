module

public import EthLib.Consensus.Proofs.DirectSafety.IndexSafety

/-!
# Quorums counted by index

Two branches that split before PQ and both cross it can name one validator by two keys.

The upgrade writes the leanXMSS key that the branch registered, or else the legacy key.

So a quorum is read as a set of indices.

A test of justification that passes gives its indices at least two thirds of the active stake.

For a run, floors weighed by index give the count with no key read.

Floors weighed by key give it too, under the assumption on legacy keys.

With distinct keys at the state of a quorum, its keys and its indices weigh the same.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The indices of a list that lie inside the registry of the state. -/
noncomputable def registryIndices {fork : Fork} (s : BeaconState preset fork)
    (indices : List ValidatorIndex) : Finset ValidatorIndex := by
  classical
  exact indices.toFinset.filter (·.toNat < s.validators.data.size)

/-- The keys of a list of indices are the keys at its indices inside the registry. -/
theorem keysAt_eq_image {fork : Fork} (s : BeaconState preset fork)
    (indices : List ValidatorIndex) :
    keysAt s indices = (registryIndices s indices).image fun i => keyAt s i.toNat := by
  classical
  ext key
  simp only [keysAt, registryIndices, List.mem_toFinset, List.mem_filterMap, Finset.mem_image,
    Finset.mem_filter, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, member, v, found, rfl⟩
    have small := (Array.getElem?_eq_some_iff.mp found).1
    exact ⟨i, ⟨member, small⟩, by simp [keyAt, found]⟩
  · rintro ⟨i, ⟨member, small⟩, rfl⟩
    exact ⟨i, member, s.validators.data[i.toNat], by simp [small], by simp [keyAt, small]⟩

/-- With distinct keys, the keys of a list of indices weigh what its registry indices weigh. -/
theorem stake_keysAt {fork : Fork} {s : BeaconState preset fork} (unique : PubkeysDistinct s)
    (indices : List ValidatorIndex) :
    Models.stake (effectiveWeight s) (keysAt s indices) =
      Models.stake (indexWeight s) (registryIndices s indices) := by
  classical
  rw [keysAt_eq_image]
  exact stake_image_keyAt unique _ fun i member => (Finset.mem_filter.mp member).2

/-- A test of justification that passes gives its indices at least two thirds of the active stake.

Both sides are weighed by index, and the active stake must be above one and a half increments.

No key is read. -/
theorem JustificationPasses.stake_le_indices {fork : Fork} {state : BeaconState preset fork}
    {indices : List ValidatorIndex} (passes : JustificationPasses state indices)
    (floor : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * Models.stake (indexWeight state)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) :
    2 * Models.stake (indexWeight state)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤
      3 * Models.stake (indexWeight state) indices.toFinset := by
  obtain ⟨_, _, _, _, totalOk, partOk, thresholdOk, weightedOk, passes⟩ := passes
  have active := getTotalActiveBalance_ok totalOk
  exact (justificationTest_iff_stake active partOk thresholdOk weightedOk floor).mp passes

/-- The indices of the registry among the active indices are all of them. -/
theorem registryIndices_active {fork : Fork} (s : BeaconState preset fork) :
    registryIndices s (getActiveValidatorIndices s (getCurrentEpoch s)) =
      (getActiveValidatorIndices s (getCurrentEpoch s)).toFinset := by
  classical
  unfold registryIndices
  rw [Finset.filter_true_of_mem]
  intro i member
  exact lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp member)

/-- An index past the registry weighs nothing, so the registry indices of a list weigh as much. -/
theorem stake_registryIndices {fork : Fork} (s : BeaconState preset fork)
    (indices : List ValidatorIndex) :
    Models.stake (indexWeight s) (registryIndices s indices) =
      Models.stake (indexWeight s) indices.toFinset := by
  classical
  unfold registryIndices Models.stake
  rw [Finset.sum_filter_of_ne]
  intro i _ weight
  by_contra outside
  apply weight
  simp [indexWeight, Array.getElem?_eq_none (Nat.le_of_not_lt outside)]

/-- The keys that a quorum counted are the keys at its indices, at the state of the quorum. -/
theorem ViewQuorum.voters_eq_keysAt {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {view : TerminalView config a} (call : ViewQuorum run view) :
    call.voters = keysAt call.state.state call.indices := by
  cases call <;> rfl

/-- The keys of the registry at the state of a quorum are distinct.

The run starts at a genesis built from deposits.

It assumes that no two keys of the run derive one legacy key at the upgrade to PQ. -/
theorem ViewQuorum.pubkeysDistinct {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {view : TerminalView config a} (call : ViewQuorum run view)
    (genesis : Genesis config checks g) (keys : ¬ LegacyKeyCollision run.legacyKeys) :
    PubkeysDistinct call.state.state := by
  cases call with
  | inl c => exact c.toEpochCall.pubkeysDistinct_of_keys genesis keys
  | inr c => exact run.pubkeysDistinct_of_keys genesis keys

/-- The indices that a quorum counts weigh at least two thirds of the active stake at its state.

An index that is counted need not be active at that state.

The weight of an index is the effective balance of its validator.

The stake floors, weighed by key, cover the calls and the last step through one epoch past `high`.

The target of the quorum is at most `high`.

The run starts at a genesis built from deposits.

It assumes that no two keys of the run derive one legacy key at the upgrade to PQ.

The start and that assumption only turn the floors into index weight.

No hypothesis keeps the run on one side of PQ. -/
theorem view_quorum_count_indices {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (genesis : Genesis config checks g)
    {high : Nat} (enough : EnoughStake run high) {view : TerminalView config a}
    (terminal : view.enough high) (call : ViewQuorum run view)
    (within : call.target.epoch.toNat ≤ high) (keys : ¬ LegacyKeyCollision run.legacyKeys) :
    2 * Models.stake (indexWeight call.state.state)
        (getActiveValidatorIndices call.state.state (getCurrentEpoch call.state.state)).toFinset ≤
      3 * Models.stake (indexWeight call.state.state) call.indices.toFinset := by
  have unique := call.pubkeysDistinct genesis keys
  have count := view_quorum_count run genesis enough terminal call within keys
  rw [call.voters_eq_keysAt, stake_keysAt unique] at count
  unfold activeKeys at count
  rwa [stake_keysAt unique, registryIndices_active, stake_registryIndices] at count

/-- Epoch calls through the epoch after `high` weigh their active indices above 1.5 increments.

The floor reads no key, so it holds or fails alike on both sides of PQ. -/
def EnoughIndexStake {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (high : Nat) : Prop :=
  ∀ call : EpochCall run, (getCurrentEpoch call.cached).toNat ≤ high + 1 →
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * Models.stake (indexWeight call.cached)
        (getActiveValidatorIndices call.cached (getCurrentEpoch call.cached)).toFinset

/-- The step of the view, if any, weighs its active indices above 1.5 increments.

This is required through the epoch after `high` and after epoch 1. -/
def TerminalView.enoughIndices {a : ForkedBeaconState preset} (view : TerminalView config a)
    (high : Nat) : Prop :=
  match view with
  | .realized => True
  | .pulled _ _ => (getCurrentEpoch a.state).toNat ≤ high + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch a.state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (indexWeight a.state)
          (getActiveValidatorIndices a.state (getCurrentEpoch a.state)).toFinset

/-- The indices that a quorum counts weigh at least two thirds of the active stake at its state.

The stake floors are weighed by index, and cover the calls and the step through `high + 1`.

The target of the quorum is at most `high`.

No key is read, so the run may cross the upgrade to PQ. -/
theorem view_quorum_index_count {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {high : Nat} (enough : EnoughIndexStake run high) {view : TerminalView config a}
    (terminal : view.enoughIndices high) (call : ViewQuorum run view)
    (within : call.target.epoch.toNat ≤ high) :
    2 * Models.stake (indexWeight call.state.state)
        (getActiveValidatorIndices call.state.state (getCurrentEpoch call.state.state)).toFinset ≤
      3 * Models.stake (indexWeight call.state.state) call.indices.toFinset := by
  cases call with
  | inl c =>
    exact c.passes.stake_le_indices
      (enough c.toEpochCall (c.currentEpoch_le.trans (Nat.add_le_add_right within 1)))
  | inr c =>
    rw [c.selected] at terminal
    -- The step counts at most one epoch past its target, so within the horizon of the floor.
    exact c.passes.stake_le_indices
      (terminal (c.currentEpoch_le.trans (Nat.add_le_add_right within 1)) c.later)

end EthLib.Consensus.DirectSafety
