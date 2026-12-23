module

public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.Transition.AssignedProposers
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Serialization.Proofs.Ssz.Typed.Rooted

/-!
# Proofs: a proposer answer on a state that a chain reaches

From Fulu a proposer answer reads the lookahead only for a served epoch.

Along a chain from a state before Fulu, or with assigned proposers, each entry names a validator.

Looking it up in the registry then cannot fail.

So, under the two bounds on slots, such an answer fails only with code 400.

Before Fulu, an empty-deposit genesis state has no active validators and returns code 500.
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


/-- Building a Phase 0 genesis state from no deposits succeeds with an empty registry. -/
private theorem exists_initializeBeaconStateFromEth1_empty
    [Serialization.Ssz.LawfulSszType (BeaconBlockBody preset .phase0)]
    (config : Config) (checks : SignatureChecks) :
    ∃ state : BeaconState preset .phase0,
      initializeBeaconStateFromEth1 config checks (Vector.replicate 32 0) 0 #[] rfl = .ok state ∧
        state.validators.data = #[] := by
  let before : Fork.phase0 < .altair := lt_altair_of_phase0 rfl
  obtain ⟨bodyRoot, hBody⟩ := Serialization.Ssz.SszType.hashTreeRoot_total
    (BeaconBlockBody.sized_of_lt (preset := preset) (fork := Fork.phase0) (by decide)
      (emptyBody (preset := preset) before))
  let state0 : BeaconState preset .phase0 :=
    emptyGenesisState (preset := preset) (config := config) before
      config.GENESIS_DELAY (Vector.replicate 32 0) 0 bodyRoot
  obtain ⟨root, hRoot⟩ := Serialization.Ssz.SszType.hashTreeRoot_total
    (Serialization.Ssz.SszType.sized_of_countsBounded (by
      dsimp [Serialization.Ssz.SszType.desc]
      rw [ite_eq_right (by decide : ¬Fork.glamsterdam ≤ Fork.phase0)]
      simp only [Serialization.Ssz.Desc.countsBounded, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.lt_trans preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt (by decide), by decide⟩)
      state0.validators)
  let state : BeaconState preset .phase0 := { state0 with genesisValidatorsRoot := root }
  have hAdd : Uint64.addChecked (0 : UInt64) config.GENESIS_DELAY = .ok config.GENESIS_DELAY :=
    Uint64.addChecked_zero_left config.GENESIS_DELAY
  have hSize : (#[] : Array Deposit).size < 2 ^ 64 := by decide
  have hBodyLift :
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot (emptyBody (preset := preset) before)) =
        .ok bodyRoot := by
    simp only [liftSsz, Except.mapError, hBody]
  have hRootLift :
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot state0.validators) = .ok root := by
    simp only [liftSsz, Except.mapError, hRoot]
  have hState0Eq : emptyGenesisState (preset := preset) (config := config) before
      config.GENESIS_DELAY (Vector.replicate 32 0) (#[] : Array Deposit).size.toUInt64 bodyRoot =
      state0 := rfl
  have hRange : List.range state0.validators.data.size = [] := by
    simp [state0, emptyGenesisState]
  refine ⟨state, ?_, ?_⟩
  · simp only [initializeBeaconStateFromEth1, liftAccessor, liftArith, Except.mapError, bind,
      Except.bind, pure, Except.pure, ensure, hAdd, hSize, ↓reduceIte,
      List.zipIdx_nil, List.foldlM_nil, hState0Eq, hBodyLift, hRootLift, hRange]
    rfl
  · simp [state, state0, emptyGenesisState]

/-- An empty-deposit genesis reaches a state with no active validators and proposer code 500. -/
theorem exists_genesis_dutiesResponse_proposer_500
    [Serialization.Ssz.LawfulSszType (BeaconBlockBody preset .phase0)]
    (config : Config) (checks : SignatureChecks)
    -- Each epoch has at least one slot.
    (positive : preset.SLOTS_PER_EPOCH ≠ 0)
    -- A launch-valid genesis requires at least one active validator.
    (needsActive : 0 < config.MIN_GENESIS_ACTIVE_VALIDATOR_COUNT.toNat) :
    -- Some genesis state has no active validators, fails launch validity, and returns code 500.
    ∃ g : ForkedBeaconState preset,
      Genesis config checks g ∧
        g.fork = .phase0 ∧
        (∀ epoch : Epoch, getActiveValidatorIndices g.state epoch = []) ∧
        isValidGenesisState config g.state = false ∧
        ∀ (kind : DutyKind) (indices : List ValidatorIndex) (genesisRoot : Root),
          (kind = .proposerV1 ∨ kind = .proposerV2) →
          ∃ error,
            dutiesResponse config g.state kind (getCurrentEpoch g.state) indices genesisRoot =
            .error error ∧ error.code = 500 := by
  obtain ⟨state, hInit, hVals⟩ :=
    exists_initializeBeaconStateFromEth1_empty (preset := preset) config checks
  let g : ForkedBeaconState preset := ⟨.phase0, state⟩
  have hActive : ∀ epoch : Epoch, getActiveValidatorIndices g.state epoch = [] := by
    intro epoch
    simp [g, getActiveValidatorIndices, hVals]
  have hInvalid : isValidGenesisState config g.state = false := by
    unfold isValidGenesisState
    rw [hActive]
    simp only [List.length_nil, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    exact .inr needsActive
  refine ⟨g, ⟨Vector.replicate 32 0, 0, #[], rfl, hInit⟩, rfl, hActive, hInvalid, ?_⟩
  intro kind indices genesisRoot version
  exact dutiesResponse_proposer_no_active version (by decide : Fork.phase0 < .fusaka)
    positive (hActive (getCurrentEpoch g.state))

end EthLib.Consensus.BeaconApi
