module

public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.Transition.AssignedProposers
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: a proposer answer on a state that a chain reaches

From Fulu a proposer answer reads the lookahead only for a served epoch.

Along a chain from a state before Fulu, or with assigned proposers, each entry names a validator.

Looking it up in the registry then cannot fail.

So, under the two bounds on slots, such an answer fails only with code 400.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Fulu, a proposer answer on a state reached along a chain fails only with code 400. -/
theorem dutiesResponse_proposer_error_code_of_chainSteps {first last : ForkedBeaconState preset}
    {kind : DutyKind} {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    {error : ErrorMessage}
    -- The first state is before Fulu or has each lookahead proposer assigned.
    (held : AssignedProposers first.state)
    -- A chain of steps leads from the first state to the last.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- From Fulu the answers read the proposers of a served epoch from the lookahead.
    (fulu : .fusaka ≤ last.fork)
    -- One of the two proposer answers.
    (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- The slots of the requested epoch fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the last state plus the length of the buffer of roots is at most `2^64`.
    (room : last.state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The proposer answer at the epoch, on the last state, fails with `error`.
    (failed : dutiesResponse config last.state kind epoch indices genesisRoot = .error error) :
    -- The error has code 400.
    error.code = 400 := by
  refine dutiesResponse_proposer_error_code fulu version slotsFit room
    (fun proposer member => ?_) failed
  -- Each proposer of the last lookahead is assigned, so its index is inside the registry.
  obtain ⟨_, found, -⟩ :=
    assignedProposers_of_chainSteps held steps fulu proposer (by simpa using member)
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- From Fulu, a proposer answer on a state that a run reaches fails only with code 400. -/
theorem dutiesResponse_proposer_error_code_of_run {g x : ForkedBeaconState preset}
    {kind : DutyKind} {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    {error : ErrorMessage}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the state `x`.
    (run : Run config checks g x)
    -- From Fulu the answers read the proposers of a served epoch from the lookahead.
    (fulu : .fusaka ≤ x.fork)
    -- One of the two proposer answers.
    (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- The slots of the requested epoch fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : x.state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The proposer answer at the epoch, on the state `x`, fails with `error`.
    (failed : dutiesResponse config x.state kind epoch indices genesisRoot = .error error) :
    -- The error has code 400.
    error.code = 400 :=
  dutiesResponse_proposer_error_code_of_chainSteps
    -- Genesis is before Fulu, so it has no lookahead.
    (AssignedProposers.of_lt_fusaka (Nat.lt_of_lt_of_le genesis.before (by decide)))
    run.chainSteps fulu version slotsFit room failed

end EthLib.Consensus.BeaconApi
