module

public import EthLib.Consensus.Proofs.Models.Ffg.Monotonicity
public import EthLib.Consensus.Proofs.Transition.FfgFinalityChain

/-!
# Proofs: a chain's finalized checkpoint in larger vote and weight sets

The chain theorem uses the votes of its block steps and the balances of its justifying states.

Adding votes and allowed weights keeps its finalized checkpoint slack-finalized.

Its validator sets and second sets stay those of the chain theorem.

This result does not identify validator indices or establish root ancestry across two chains.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Ffg

variable {ν β : Type*} {block : Root → β}

/-- Adding attestation data adds votes to the model. -/
theorem ffgVotes_mono {attested more : Set (ν × AttestationData)} (included : attested ⊆ more) :
    ffgVotes block attested ⊆ ffgVotes block more :=
  Set.image_mono included

variable {preset : Preset} {config : Config} {checks : SignatureChecks} [Preorder β]
  {attested : Set (ValidatorIndex × AttestationData)}
  {W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)}

/-- A chain's finalized checkpoint remains slack-finalized with more votes and allowed weights. -/
theorem slackFinalized_activeSetAt_of_chainSteps_of_subset
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The block roots span at least three epochs.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The RANDAO mixes span more than the seed lookahead plus 2 epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A fork, a state `state` and the eth1 block hash.
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    -- The eth1 timestamp and the deposits of genesis.
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The fork is Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from those inputs gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    -- Steps of a chain take `state` to `last`.
    {last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    (early : last.fork < .pq)
    -- Each step on a run from `state` to `last` meets the stake and root-order bounds.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepBounds block forked after)
    -- The weights `W` of each checkpoint contain the justifying balances of the run.
    (weights : ∀ c, justifyingBalances config checks block ⟨fork, state⟩ last c ⊆ W c)
    -- The set `attested` contains the votes of the run.
    (votes : runVotes config checks ⟨fork, state⟩ last ⊆ attested) :
    -- The finalized checkpoint of `last` is slack-finalized with the votes of `attested`.
    SlackFinalized (fun c => activeSetAt last.state c.epoch)
      -- The validator sets are the active sets that `last` reads, and the weights are `W`.
      (fun c => activeSetAt last.state (c.epoch + 1)) W (block (Vector.replicate 32 0))
      (ffgVotes block attested) (last.state.finalizedCheckpoint.toFfg block) :=
  (slackFinalized_activeSetAt_of_chainSteps positive window apart computed steps early meets).mono
    weights (ffgVotes_mono votes)

end EthLib.Consensus
