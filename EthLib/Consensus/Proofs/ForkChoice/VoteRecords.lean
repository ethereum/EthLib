module

public import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
public import EthLib.Consensus.Proofs.ForkChoice.Network
import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins

/-!
# Proofs: the latest vote of a validator never goes back

This module proves that handlers preserve latest votes and never lower their rank.

The paper's latest-vote filter is in [arXiv 2405.00549v4, Section 3.1, LMD-GHOST][fcr].

A store keeps at most one latest vote for each validator.

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store after : Store preset}

/-- An attestation keeps each latest vote, or replaces it with a vote of a later rank. -/
theorem onAttestation_latestMessages_rank {checks : SignatureChecks}
    {attestation : Attestation preset fork} {source : AttestationSource fork} {j : ValidatorIndex}
    {old : LatestMessage fork}
    (attested : store.onAttestation config checks attestation source = .ok after)
    (found : store.latestMessages[j]? = some ⟨fork, old⟩) :
    ∃ m : LatestMessage fork, after.latestMessages[j]? = some ⟨fork, m⟩ ∧ old.rank ≤ m.rank := by
  obtain ⟨stored, -, attesters, -, -, storing, -, -, -, -, -, rfl⟩ := onAttestation_steps attested
  have kept := (storeTargetCheckpointState_kept storing).1
  -- A vote replaces a latest vote only with a later rank.
  --
  -- The rank is the target epoch before Gloas, and the slot from Gloas.
  exact foldl_recordVote_rank attesters (kept ▸ found)

end Store

namespace Models.Network

/-- A move of an honest store keeps each latest vote, or replaces it with one of a later rank. -/
theorem Handles.latestMessages_rank {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset} {j : ValidatorIndex} {old : LatestMessage fork}
    (handles : Handles config checks sources time view store after)
    (found : store.latestMessages[j]? = some ⟨fork, old⟩) :
    ∃ m : LatestMessage fork, after.latestMessages[j]? = some ⟨fork, m⟩ ∧ old.rank ≤ m.rank := by
  cases handles with
  | tick _ _ ticked =>
    exact ⟨old, by simpa only [(Store.onTick_checkpointStates_latestMessages ticked).2]
      using found, UInt64.le_refl _⟩
  | block _ added =>
    exact ⟨old, by simpa only [(Store.onBlock_checkpointStates_latestMessages added).2]
      using found, UInt64.le_refl _⟩
  | blockAttestation _ _ _ _ attested =>
    exact Store.onAttestation_latestMessages_rank attested found
  | blockAttesterSlashing _ _ _ _ slashed =>
    exact ⟨old, by
      simpa only [(Store.onAttesterSlashing_checkpointStates_latestMessages slashed).2]
        using found, UInt64.le_refl _⟩
  | attestation _ attested => exact Store.onAttestation_latestMessages_rank attested found
  -- An attester slashing adds equivocators, and leaves the latest votes as they are.
  | attesterSlashing _ slashed =>
    exact ⟨old, by
      simpa only [(Store.onAttesterSlashing_checkpointStates_latestMessages slashed).2]
        using found, UInt64.le_refl _⟩
  | payloadAttestation _ voted =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ⟨old, found, UInt64.le_refl _⟩
  | envelope _ accepted =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ⟨old, found, UInt64.le_refl _⟩

/-- Along an execution, a store keeps each latest vote, or holds one of a later rank.

The network model freezes non-honest local states.

This does not describe arbitrary Byzantine updates to a local state. -/
theorem Execution.latestMessages_rank {ν κ : Type*} [DecidableEq ν] {config : Config}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- The statements that each message signs, and the messages that each node may send.
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset → Message preset fork → Prop}
    -- An execution of the fork choice with honest nodes `J`, and a node `u`.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J) {u : ν}
    -- Event `k` is at or after event `n`.
    {n k : ℕ} (le : n ≤ k) {j : ValidatorIndex} {old : LatestMessage fork}
    -- The store of `u` at event `n` holds the latest vote `old` of the validator `j`.
    (found : ((e.world n).state u).latestMessages[j]? = some ⟨fork, old⟩) :
    ∃ m : LatestMessage fork,
      -- The store of `u` at event `k` holds a latest vote `m` of the validator `j`.
      ((e.world k).state u).latestMessages[j]? = some ⟨fork, m⟩ ∧ old.rank ≤ m.rank := by
  induction k, le using Nat.le_induction with
  | base => exact ⟨old, found, UInt64.le_refl _⟩
  | succ k _ ih =>
    rcases e.state_succ k u with same | ⟨_, moved⟩
    · exact same ▸ ih
    · obtain ⟨m, held, later⟩ := ih
      obtain ⟨latest, held', later'⟩ := moved.latestMessages_rank held
      exact ⟨latest, held', UInt64.le_trans later later'⟩

end Models.Network

end EthLib.Consensus
