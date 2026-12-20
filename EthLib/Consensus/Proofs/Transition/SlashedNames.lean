module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.TargetUpgrades
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedFlagsBlock

/-!
# Proofs: a validator becomes slashed only through a slashing of a block

A block sets a slashed flag only at a position that one of its slashings names.

That is the proposer of a proposer slashing, or an index that an attester slashing names.

A slot sets no slashed flag, so along a run the same holds for the blocks of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}


/-- The positions that the slashings of a block name. -/
def BeaconBlock.SlashingNames {fork : Fork} (block : BeaconBlock preset fork) (position : Nat) :
    Prop :=
  -- The proposer of a proposer slashing of the block.
  (∃ slashing ∈ block.body.proposerSlashings.data.toList,
    slashing.signedHeader1.message.proposerIndex.toNat = position) ∨
  -- An index that both attestations of an attester slashing of the block hold.
  ∃ slashing ∈ block.body.attesterSlashings.data.toList,
    ∃ index ∈ slashingIndices slashing, index.toNat = position

/-- The slashings of a block keep the slashed flag at each position that none of them names. -/
theorem slashedFlagAt_slashings {fork : Fork} {block : BeaconBlock preset fork}
    {state proposed slashed : BeaconState preset fork}
    -- The proposer slashings of the block take `state` to `proposed`.
    (proposersOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) state = .ok proposed)
    -- The attester slashings of the block take `proposed` to `slashed`.
    (attestersOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok slashed)
    -- No slashing of the block names `position`.
    {position : Nat} (outside : ¬ block.SlashingNames position) :
    -- The flag at `position` is the same after the slashings.
    slashedFlagAt slashed position = slashedFlagAt state position :=
  (slashedFlagAt_foldlM id slashingIndices
    (fun _ _ _ ok position => slashedFlagAt_processAttesterSlashing ok position) attestersOk
    position fun slashing member index named same =>
      outside (.inr ⟨slashing, member, index, named, same⟩)).trans
  (slashedFlagAt_foldlM id (fun slashing => [slashing.signedHeader1.message.proposerIndex])
    (fun _ _ _ ok position other =>
      slashedFlagAt_processProposerSlashing ok position (other _ List.mem_cons_self))
    proposersOk position fun slashing member _ named same =>
      outside (.inl ⟨slashing, member, List.mem_singleton.mp named ▸ same⟩))

/-- **A block sets a slashed flag only at a validator that one of its slashings names.**

It is the proposer of a proposer slashing.

Otherwise both attestations of an attester slashing hold its index. -/
theorem processBlock_slashed_of_slashed {fork : Fork} {state after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (ok : processBlock config checks engine state block = .ok after)
    -- The validator at `position` is slashed after the block.
    {position : Nat} (marked : slashedFlagAt after position = some true) :
    -- Either it was slashed before the block, or a slashing of the block names it.
    slashedFlagAt state position = some true ∨ block.SlashingNames position :=
  slashedFlagAt_processBlock ok position marked

/-- The positions that the slashings of the block of a step name; a slot step names none. -/
def Step.SlashingNames {x y : ForkedBeaconState preset} :
    Step config checks x y → Nat → Prop
  | .slot _, _ => False
  | .block _ signed _ _, position => signed.message.SlashingNames position

/-- A step sets a slashed flag only at a position that the slashings of its block name. -/
theorem Step.slashed_of_slashed {x y : ForkedBeaconState preset}
    -- A step from `x` to `y`.
    (step : Step config checks x y)
    -- The validator at `position` is slashed at `y`.
    {position : Nat} (marked : slashedFlagAt y.state position = some true) :
    -- Either it was slashed at `x`, or a slashing of the block of the step names it.
    slashedFlagAt x.state position = some true ∨ step.SlashingNames position := by
  cases step with
  | slot ok =>
    -- Slots and upgrades set no slashed flag.
    exact .inl (SlashedFlagsBack.of_advanceSlotAcross ok position marked)
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_slashed_of_slashed blockRun.processedOk marked

/-- **Along a run, a validator becomes slashed only through a slashing of a block of the run.**

A validator slashed at the end of the run was slashed at its start.

Otherwise a block of the run has a slashing that names it. -/
theorem Run.slashed_of_slashed {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The validator at `position` is slashed at `y`.
    {position : Nat} (marked : slashedFlagAt y.state position = some true) :
    -- Either it was slashed at `x`.
    slashedFlagAt x.state position = some true ∨
      -- Or a step of the run carries a block whose slashings name it.
      ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w),
        run.Contains step ∧ step.SlashingNames position := by
  induction run with
  | nil => exact .inl marked
  | snoc pre step ih =>
    rcases step.slashed_of_slashed marked with before | named
    · rcases ih before with start | ⟨u, w, earlier, member, named⟩
      · exact .inl start
      · exact .inr ⟨u, w, earlier, .earlier member step, named⟩
    · exact .inr ⟨_, _, step, .last pre step, named⟩


end EthLib.Consensus
