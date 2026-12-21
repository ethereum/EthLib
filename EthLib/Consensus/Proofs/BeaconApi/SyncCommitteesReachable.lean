module

public import EthLib.Consensus.Proofs.BeaconApi.Committees
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: the sync committees answer along a chain

Along a chain from a state whose registry holds the committee keys, every state from Altair does.

So the lookup of each seat succeeds, and every error of the answer has code 400.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Along a chain from a state whose registry holds the committee keys, the answer errs with 400.

The first state may be at any fork, with no run behind it. -/
theorem syncCommitteesResponse_error_code_of_chain {first last : ForkedBeaconState preset}
    -- A chain of slot and block steps from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- From Altair to Heze, the registry of `first` holds every key of both sync committees.
    (held : ∀ during : .altair ≤ first.fork ∧ first.fork < .pq,
      (∀ key ∈ (first.state.currentSyncCommittee during).value.pubkeys.toList,
        key ∈ validatorKeys first.state) ∧
      (∀ key ∈ (first.state.nextSyncCommittee during).value.pubkeys.toList,
        key ∈ validatorKeys first.state))
    {epoch : Option Epoch} {error : ErrorMessage}
    -- The sync committees endpoint fails on `last`.
    (failed : syncCommitteesResponse last.state epoch = .error error) :
    -- The error has code 400.
    error.code = 400 := by
  have holder (key) (member : key ∈ validatorKeys last.state) :
      ∃ validator ∈ last.state.validators.data, validator.pubkey = key := by
    simpa [validatorKeys] using member
  refine syncCommitteesResponse_error_code_of_keys (fun during => ?_) failed
  obtain ⟨current, next⟩ := syncCommittee_keys_of_chainSteps steps held during
  exact ⟨fun key member => holder key (current key member),
    fun key member => holder key (next key member)⟩

/-- Every error of the sync committees answer on a state of a run from a genesis has code 400.

The genesis is built from deposits. -/
theorem syncCommitteesResponse_error_code_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) {epoch : Option Epoch}
    {error : ErrorMessage} (failed : syncCommitteesResponse x.state epoch = .error error) :
    error.code = 400 :=
  syncCommitteesResponse_error_code_of_chain run.chainSteps
    (fun during => (Nat.not_le_of_lt genesis.before during.1).elim) failed

end EthLib.Consensus.BeaconApi
