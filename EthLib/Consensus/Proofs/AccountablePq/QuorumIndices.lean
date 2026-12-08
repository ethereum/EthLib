module

public import EthLib.Consensus.Proofs.DirectSafety.IndexSafety

/-!
# Quorums counted by index

Two branches that split before PQ and both cross it can name one validator by two keys.

The upgrade writes on each branch the leanXMSS key that the branch registered for the validator.

The index in the registry of the shared prefix names the validator on both branches.

So a quorum is read as a set of indices.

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

/-- The indices that the quorum counted. -/
def ViewQuorum.indices {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {view : TerminalView config a} (call : ViewQuorum run view) : List ValidatorIndex :=
  match call with
  | .inl c => c.indices
  | .inr c => c.indices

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

/-- The indices that a quorum counts hold at least two thirds of the active stake at its state.

The weight of an index is the effective balance of its validator.

The stake floors cover the epoch calls and the final step up to one epoch past `high`.

The target of the quorum is at most `high`.

The run starts at a genesis built from deposits.

It assumes that no two keys of the run derive one legacy key at the upgrade to PQ.

No hypothesis keeps the run on one side of PQ. -/
theorem view_quorum_count_indices {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (genesis : Genesis config checks g)
    {high : Nat} (enough : EnoughStake run high) {view : TerminalView config a}
    (terminal : view.enough high) (call : ViewQuorum run view)
    (within : call.target.epoch.toNat ≤ high) (keys : ¬ LegacyKeyCollision run.legacyKeys) :
    2 * Models.stake (indexWeight call.state.state) (registryIndices call.state.state
        (getActiveValidatorIndices call.state.state (getCurrentEpoch call.state.state))) ≤
      3 * Models.stake (indexWeight call.state.state)
        (registryIndices call.state.state call.indices) := by
  have unique := call.pubkeysDistinct genesis keys
  have count := view_quorum_count run genesis enough terminal call within keys
  rw [call.voters_eq_keysAt, stake_keysAt unique] at count
  unfold activeKeys at count
  rwa [stake_keysAt unique] at count

end EthLib.Consensus.DirectSafety
