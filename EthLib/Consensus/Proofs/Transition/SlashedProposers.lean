module

public import EthLib.Consensus.Proofs.Transition.ProposerLookahead
public import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Remaining proposer duties of a slashed validator

[EIP-7917] keeps each cached assignment until its slot.

From Gloas, [EIP-8045] excludes slashed validators from new draws.

[EIP-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification
[EIP-8045]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8045.md#specification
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
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  obtain ⟨boundary, epoch⟩ | ⟨inner, same⟩ := processEpochIfLastSlot_cases epochedOk
  · -- The first slot of the new epoch is one epoch past the old origin.
    have moved : currentEpochStart run.result =
        currentEpochStart s + preset.SLOTS_PER_EPOCH.toNat := by
      simp only [currentEpochStart, getCurrentEpoch_toNat]
      rw [nextSlot_epoch_of_boundary run.next_toNat boundary, Nat.add_mul, Nat.one_mul]
    rw [moved] at low found
    let k := slot - (currentEpochStart s + preset.SLOTS_PER_EPOCH.toNat)
    change (run.epoched.proposerLookahead fulu)[k]? = some index at found
    by_cases kept : k + preset.SLOTS_PER_EPOCH.toNat <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat
    · -- A retained entry was one epoch farther along in the old lookahead.
      rw [processEpoch_proposerLookahead fulu epoch kept] at found
      rw [show slot - currentEpochStart s = k + preset.SLOTS_PER_EPOCH.toNat by
        unfold k
        omega]
      exact found
    -- The last epoch comes from a draw on the resulting registry.
    obtain ⟨_, last, -, drawn, row⟩ := processEpoch_proposerLookahead_last fulu epoch
    let start := preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat
    have inside := (Vector.getElem?_eq_some_iff.mp found).1
    rw [Nat.add_mul, Nat.one_mul] at inside kept
    have pos := row (k - start) (by unfold start; omega)
    rw [show start + (k - start) = k by unfold start; omega] at pos
    have eq := Option.some.inj (found.symm.trans pos)
    obtain ⟨v, read, clean⟩ := (getBeaconProposerIndices_spec gloas drawn index
      (by rw [eq]; simp)).2
    change slashedFlag run.epoched index = .ok true at marked
    rw [slashedFlag, getValidator_eq_ok_iff.mpr read] at marked
    exact absurd ((Except.ok.inj marked).symm.trans clean) (by decide)
  · -- Within an epoch the slot moves, but the lookahead and its origin stay fixed.
    have unmoved : currentEpochStart run.result = currentEpochStart s := by
      simp only [currentEpochStart, getCurrentEpoch_toNat]
      rw [nextSlot_epoch_of_inside run.next_toNat inner]
    rw [unmoved, AdvanceSlotRun.result, same] at found
    exact found

variable {first : BeaconState preset .glamsterdam} {last : ForkedBeaconState preset}

/-- The remaining lookahead entries of a slashed validator are exactly its initial ones. -/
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
        -- No upgrade follows Gloas.
        have same := processUpgrades_eq_of_fork_le upgraded (Nat.le_trans (Fork.le_last _) gloas)
        subst last
        apply proposerLookahead_of_advanceSlot_of_slashed gloas advancedOk stays _ found
        refine Nat.le_trans ?_ early
        rw [currentEpochStart, getCurrentEpoch_toNat]
        exact Nat.div_mul_le_self _ _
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

/-- A run computes a slashed proposer exactly at the slots that already named it at the start. -/
theorem Run.getBeaconProposerIndex_iff_of_slashed
    (run : Run config checks ⟨.glamsterdam, first⟩ last)
    (marked : slashedFlag first index = .ok true) :
    getBeaconProposerIndex last.state = .ok index ↔
      (first.proposerLookahead (by decide))[last.state.slot.toNat - currentEpochStart first]? =
        some index := by
  rw [← run.proposerLookahead_iff_of_slashed marked (Nat.le_refl _)]
  have fulu : .fusaka ≤ last.fork :=
    Nat.le_trans (by dsimp only; decide) (fork_le_of_chainSteps run.chainSteps)
  -- The proposer read uses the slot's position within its epoch.
  have pos : last.state.slot.toNat - currentEpochStart last.state =
      (last.state.slot % preset.SLOTS_PER_EPOCH).toNat := by
    rw [currentEpochStart, getCurrentEpoch_toNat, UInt64.toNat_mod]
    have := Nat.mod_add_div' last.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    omega
  simp only [getBeaconProposerIndex, fulu, ↓reduceDIte, pos]
  split
  · rename_i zero
    simp [zero, throw, throwThe, MonadExceptOf.throw]
  · rename_i nonzero
    rw [Vector.getElem?_eq_getElem (Nat.lt_of_lt_of_le (toNat_mod_lt nonzero)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))]
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq]

/-- On mainnet a validator slashed at the start cannot be the proposer two epochs on or later. -/
theorem Run.getBeaconProposerIndex_ne_of_slashed_of_two_epochs_le
    -- The states use the mainnet preset.
    {first : BeaconState .mainnet .glamsterdam} {last : ForkedBeaconState .mainnet}
    -- The run starts on Gloas.
    (run : Run config checks ⟨.glamsterdam, first⟩ last)
    -- The validator is already slashed.
    (marked : slashedFlag first index = .ok true)
    -- The run reaches at least the second epoch after its initial epoch.
    (later : (getCurrentEpoch first).toNat + 2 ≤ (getCurrentEpoch last.state).toNat) :
    -- The proposer read cannot return this validator.
    getBeaconProposerIndex last.state ≠ .ok index := by
  intro read
  have inside := (Vector.getElem?_eq_some_iff.mp
    ((run.getBeaconProposerIndex_iff_of_slashed marked).mp read)).1
  -- Mainnet stores 64 entries from the first slot of the initial epoch.
  change last.state.slot.toNat - (getCurrentEpoch first).toNat * 32 < 64 at inside
  rw [getCurrentEpoch_toNat last.state] at later
  change (getCurrentEpoch first).toNat + 2 ≤ last.state.slot.toNat / 32 at later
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
    -- The block succeeds with the state root check.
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
