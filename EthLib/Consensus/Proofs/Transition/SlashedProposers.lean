module

public import EthLib.Consensus.Proofs.Transition.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Remaining proposer duties of a slashed validator

[EIP-7917] never redraws a lookahead entry: each epoch step only moves it one epoch closer.

From Gloas, [EIP-8045] excludes slashed validators from new draws.

[EIP-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification
[EIP-8045]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8045.md#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {index : ValidatorIndex}

/-- A slot step can only carry a slashed proposer's entry over from the old lookahead. -/
private theorem proposerLookahead_of_advanceSlot_of_slashed
    -- The fork is Gloas or later.
    {fork : Fork} {s t : BeaconState preset fork} (gloas : .glamsterdam ≤ fork)
    -- The slot step takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t)
    -- The validator is slashed in the resulting registry.
    (marked : slashedFlag t index = .ok true)
    -- The slot lies in or after the new current epoch.
    {slot : Nat} (low : currentEpochStart t ≤ slot)
    -- The new lookahead names the validator for that slot.
    (found : (t.proposerLookahead (Nat.le_trans (by decide) gloas))[slot - currentEpochStart t]? =
      some index) :
    -- The old lookahead already named it for that slot.
    (s.proposerLookahead (Nat.le_trans (by decide) gloas))[slot - currentEpochStart s]? =
      some index := by
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) gloas
  have shifted := proposerLookaheadShifted_advanceSlot (fork := fork) ok
  by_cases covered : slot < currentEpochStart s +
      (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat
  · -- A slot that both lookaheads cover keeps its entry.
    rw [← shifted.2 fulu fulu slot low covered]
    exact found
  -- A slot past the old lookahead comes from a draw, which excludes slashed validators.
  obtain ⟨_, _, -, drawn, member⟩ :=
    proposerLookahead_advanceSlot_drawn fulu ok (Nat.le_of_not_lt covered) found
  obtain ⟨v, read, clean⟩ := (getBeaconProposerIndices_spec gloas drawn index member).2
  rw [slashedFlag, getValidator_eq_ok_iff.mpr read] at marked
  exact absurd ((Except.ok.inj marked).symm.trans clean) (by decide)

variable {first : BeaconState preset .glamsterdam} {last : ForkedBeaconState preset}

/-- The remaining entries of a validator slashed at the start are exactly its initial ones. -/
theorem Run.proposerLookahead_iff_of_slashed
    -- The run starts on Gloas.
    (run : Run config checks ⟨.glamsterdam, first⟩ last)
    -- The validator is slashed in the initial state.
    (marked : slashedFlag first index = .ok true)
    -- The slot is the last slot reached or a later one.
    {slot : Nat} (early : last.state.slot.toNat ≤ slot) :
    -- The final lookahead names the validator for this slot.
    (last.state.proposerLookahead (Nat.le_trans (by dsimp only; decide)
      (fork_le_of_chainSteps run.chainSteps)))[slot - currentEpochStart last.state]? = some index ↔
      -- This holds exactly when the initial lookahead names it for the same slot.
      (first.proposerLookahead (by decide))[slot - currentEpochStart first]? = some index := by
  constructor
  · intro found
    induction run with
    | nil => exact found
    | @snoc middle last pre step ih =>
      apply ih (Nat.le_trans step.chainStep.slot_le early)
      have gloas : .glamsterdam ≤ middle.fork := fork_le_of_chainSteps pre.chainSteps
      have stays := (pre.snoc step).slashedPersistence.slashedFlag_true marked
      cases step with
      | slot ok =>
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        -- An upgrade from Gloas keeps the lookahead, the epoch and the slashed flags.
        have moved := processUpgrades_fork_le upgraded
        have later : Fork.glamsterdam ≤ last.fork := Nat.le_trans gloas moved
        have kept := processUpgrades_read_of_glamsterdam_le
          (read := fun fork state => ((if h : .glamsterdam ≤ fork then
            some (state.proposerLookahead (Nat.le_trans (by decide) h)) else none),
            currentEpochStart state, slashedFlag state index))
          (fun _ => rfl) upgraded gloas
        dsimp only at kept
        simp only [gloas, later, ↓reduceDIte, Prod.mk.injEq, Option.some.injEq] at kept
        obtain ⟨lookahead, start, flag⟩ := kept
        rw [lookahead, start] at found
        rw [flag] at stays
        apply proposerLookahead_of_advanceSlot_of_slashed gloas advancedOk stays _ found
        have low : currentEpochStart advanced ≤ advanced.slot.toNat := by
          rw [currentEpochStart, getCurrentEpoch_toNat]
          exact Nat.div_mul_le_self _ _
        rw [processUpgrades_slot upgraded] at early
        exact Nat.le_trans low early
      | block engine signed due ok =>
        -- A block keeps both the lookahead and the epoch.
        obtain ⟨block, rfl⟩ := applySignedBlock_steps ok
        dsimp only at found ⊢
        rw [processBlock_proposerLookahead block.processedOk, currentEpochStart,
          (frame_processBlock block.processedOk).epochs.1] at found
        exact found
  · intro found
    have low : currentEpochStart first ≤ first.slot.toNat := by
      rw [currentEpochStart, getCurrentEpoch_toNat]
      exact Nat.div_mul_le_self _ _
    exact run.proposerLookahead_getElem? (by dsimp only; decide)
      (Nat.le_trans low (Nat.le_trans (slot_le_of_chainSteps run.chainSteps) early)) found early

/-- A validator slashed at the start is the proposer at the slot reached iff the start names it. -/
theorem Run.getBeaconProposerIndex_iff_of_slashed
    -- The run starts on Gloas.
    (run : Run config checks ⟨.glamsterdam, first⟩ last)
    -- The validator is slashed in the initial state.
    (marked : slashedFlag first index = .ok true) :
    -- The last state computes the validator as its proposer.
    getBeaconProposerIndex last.state = .ok index ↔
      -- This holds exactly when the initial lookahead names it for the slot reached.
      (first.proposerLookahead (by decide))[last.state.slot.toNat - currentEpochStart first]? =
        some index := by
  rw [getBeaconProposerIndex_eq_ok_iff_proposerLookahead
    (Nat.le_trans (by dsimp only; decide) (fork_le_of_chainSteps run.chainSteps))]
  exact run.proposerLookahead_iff_of_slashed marked (Nat.le_refl _)

/-- A validator slashed at the start is never the proposer after the initial lookahead ends.

The lookahead covers the initial epoch and the `MIN_SEED_LOOKAHEAD` epochs after it. -/
theorem Run.getBeaconProposerIndex_ne_of_slashed_of_lookahead_passed
    -- The run starts on Gloas.
    (run : Run config checks ⟨.glamsterdam, first⟩ last)
    -- The validator is slashed in the initial state.
    (marked : slashedFlag first index = .ok true)
    -- The run reaches an epoch past those that the initial lookahead covers.
    (later : (getCurrentEpoch first).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤
      (getCurrentEpoch last.state).toNat) :
    -- The proposer read cannot return this validator.
    getBeaconProposerIndex last.state ≠ .ok index := by
  intro read
  have inside := (Vector.getElem?_eq_some_iff.mp
    ((run.getBeaconProposerIndex_iff_of_slashed marked).mp read)).1
  rw [currentEpochStart, getCurrentEpoch_toNat first] at inside
  rw [getCurrentEpoch_toNat last.state, getCurrentEpoch_toNat first] at later
  -- The lookahead holds an entry, so an epoch has at least one slot.
  have pos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp only [zero, Nat.mul_zero] at inside; omega
  have reached := (Nat.le_div_iff_mul_le pos).mp later
  have start := Nat.div_mul_le_self first.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at reached
  rw [Nat.add_mul, Nat.one_mul] at inside
  omega

/-- No block of the run occupies a slot assigned to an initially slashed validator. -/
theorem Run.proposerLookahead_ne_of_block_of_slashed
    -- The run starts on Gloas.
    (run : Run config checks ⟨.glamsterdam, first⟩ last)
    -- The validator is slashed in the initial state.
    (marked : slashedFlag first index = .ok true)
    -- The block, its engine and the states before and after the block.
    {fork : Fork} {before after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No upgrade is due before the block.
    {due : upgradeDue config ⟨fork, before⟩ = false}
    -- The block succeeds with its state root checked.
    {ok : applySignedBlock config checks engine before signed true = .ok after}
    -- The run contains this block step.
    (member : run.Contains (.block engine signed due ok)) :
    -- The initial lookahead does not name this validator for the block's slot.
    (first.proposerLookahead (by decide))[signed.message.slot.toNat - currentEpochStart first]? ≠
      some index := by
  obtain ⟨pre, _, _⟩ := run.contains_split _ member
  have gloas : .glamsterdam ≤ fork := fork_le_of_chainSteps pre.chainSteps
  obtain ⟨block, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨_, _, _, _, _, parent, header, -⟩ := processBlock_steps gloas block.processedOk
  obtain ⟨slot, -, chosen, -, v, read, clean⟩ := processBlockHeader_checks header
  -- Processing the parent payload keeps the slot and its proposer and never clears a slashing.
  have frame := frame_processParentExecutionPayload parent
  rw [getBeaconProposerIndex_processParentExecutionPayload parent] at chosen
  rw [slot, frame.slot]
  intro found
  have assigned := (pre.getBeaconProposerIndex_iff_of_slashed marked).mpr found
  have stays := (pre.slashedPersistence.trans (.of_frame frame.toFrame)).slashedFlag_true marked
  rw [Except.ok.inj (assigned.symm.trans chosen), slashedFlag, read] at stays
  exact absurd ((Except.ok.inj stays).symm.trans clean) (by decide)

end EthLib.Consensus
