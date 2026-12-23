module

public import EthLib.Consensus.Proofs.Transition.Totality.Signers
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.FfgStake

/-!
# Proofs: the exits and the signers in the epoch of the upgrade to PQ

The upgrade to PQ makes each validator without a PQ registration inactive from its epoch on.

In that epoch, no validator exits at the boundary only if each one active before is registered.

Signers of the previous epoch without a registration can break the bound on the signers.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- Before the epoch of the upgrade, activity along the run is activity before the upgrade.

In that epoch, only the validators that hold a PQ registration stay active. -/
private theorem isActiveAt_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after)
    -- The epoch is at or before the epoch of the upgrade.
    {epoch : Epoch} (within : epoch ≤ getCurrentEpoch pre) (position : Nat) :
    -- Activity before the upgrade, cut in its epoch to the registered validators.
    isActiveAt last.state epoch position = (isActiveAt pre epoch position &&
      (decide (epoch < getCurrentEpoch pre) ||
        (getValidatorPqRegistrations pre).any (·.validatorIndex == position.toUInt64))) := by
  have same : getCurrentEpoch after = getCurrentEpoch pre := by
    unfold getCurrentEpoch
    rw [(upgradeFrame_upgradeToPq computed).slot]
  have kept := activeKept_of_chainSteps run.chainSteps (.inr (Nat.le_refl _)) epoch
    (UInt64.le_trans within (same ▸ getCurrentEpoch_le_activityFixedEpoch after)) position
  rw [kept, ← upgradeToPq_isActiveAt computed]

/-- No exit at the boundary means each unslashed validator active before stays active. -/
private theorem noExitAtBoundary_iff_isActiveAt {state : BeaconState preset fork} :
    NoExitAtBoundary state ↔ ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      v.slashed = false → isActiveAt state (getPreviousEpoch state) i = true →
        isActiveAt state (getCurrentEpoch state) i = true := by
  constructor
  · intro noExit i v found clean active
    simp only [isActiveAt, found] at active ⊢
    exact noExit.isActiveValidator_currentEpoch (Array.mem_of_getElem? found) clean active
  · intro stay v member clean active exits
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have found := Array.getElem?_eq_getElem inside
    generalize state.validators.data[i] = v at *
    have now := stay i v found clean (isActiveAt_eq_true_iff.mpr ⟨v, found, active⟩)
    simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator,
      Bool.and_eq_true, decide_eq_true_eq, exits] at now
    exact UInt64.lt_irrefl _ now.2

/-- In the epoch of the upgrade after genesis, consider each unslashed validator active before.

No validator exits at the boundary exactly when each such one stays active and is registered. -/
theorem noExitAtBoundary_iff_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after)
    -- The run stays in the epoch of the upgrade.
    (same : getCurrentEpoch last.state = getCurrentEpoch pre)
    -- The epoch of the upgrade is past genesis.
    (late : 0 < (getCurrentEpoch pre).toNat) :
    -- No validator exits at the boundary exactly when
    NoExitAtBoundary last.state ↔
      ∀ (position : Nat) (validator : Validator),
        -- each unslashed validator of the last state that was active in the epoch before
        last.state.validators.data[position]? = some validator → validator.slashed = false →
        isActiveAt pre (getPreviousEpoch pre) position = true →
          -- is active in the epoch of the upgrade by the state before the upgrade,
          isActiveAt pre (getCurrentEpoch pre) position = true ∧
            -- and a PQ registration names it.
            ∃ registration ∈ getValidatorPqRegistrations pre,
              registration.validatorIndex = position.toUInt64 := by
  have previous : getPreviousEpoch last.state = getPreviousEpoch pre := by
    rw [← UInt64.toNat_inj, getPreviousEpoch_toNat, getPreviousEpoch_toNat, same]
  have before : getPreviousEpoch pre < getCurrentEpoch pre := by
    rw [UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat]
    omega
  rw [noExitAtBoundary_iff_isActiveAt, previous, same]
  refine forall_congr' fun position => forall_congr' fun validator =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [isActiveAt_of_upgradeToPq run computed (UInt64.le_of_lt before),
    isActiveAt_of_upgradeToPq run computed (UInt64.le_refl _), decide_eq_true before,
    decide_eq_false (UInt64.lt_irrefl _), Bool.true_or, Bool.and_true, Bool.false_or,
    Bool.and_eq_true, Array.any_eq_true']
  simp only [beq_iff_eq]

/-- In the epoch of the upgrade, the bound on the signers can fail once the roots are cached.

It fails when the unregistered signers outweigh the active validators that did not sign. -/
theorem not_signersWithinActive_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after)
    -- The run stays in the epoch of the upgrade.
    (same : getCurrentEpoch last.state = getCurrentEpoch pre)
    -- A participation flag.
    (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length)
    {signers : List ValidatorIndex} {total signed left absent : Gwei}
    {cached : BeaconState preset last.fork}
    -- The unslashed validators that set the flag in the previous epoch.
    (signersOk : getUnslashedParticipatingIndices last.state
      (Nat.le_trans (show Fork.altair ≤ .pq by decide) (fork_le_of_chainSteps run.chainSteps))
      flag.val.toUInt64 (getPreviousEpoch last.state) = .ok signers)
    -- The active balance of the last state.
    (totalOk : getTotalActiveBalance last.state = .ok total)
    -- The balance of the signers.
    (signedOk : getTotalBalance last.state signers = .ok signed)
    -- The balance of the signers that no PQ registration names.
    (leftOk : getTotalBalance last.state (signers.filter fun index =>
      !(getValidatorPqRegistrations pre).any (·.validatorIndex == index)) = .ok left)
    -- The balance of the active validators that did not sign.
    (absentOk : getTotalBalance last.state
      ((getActiveValidatorIndices last.state (getCurrentEpoch last.state)).filter fun index =>
        !signers.contains index) = .ok absent)
    -- The unregistered signers outweigh the active validators that did not sign.
    (more : absent < left)
    -- The roots of the slot are cached.
    (cachedOk : processSlot last.state = .ok cached) :
    -- The bound on the signers fails at the cached state.
    ¬ SignersWithinActive config cached := by
  intro within
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  have bounded := (within total totalOk).2 _ flag signers signed signersOk signedOk
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  obtain ⟨-, -, signedEq⟩ := getTotalBalance_ok_iff_stake.mp signedOk
  obtain ⟨-, -, leftEq⟩ := getTotalBalance_ok_iff_stake.mp leftOk
  obtain ⟨-, -, absentEq⟩ := getTotalBalance_ok_iff_stake.mp absentOk
  generalize activeEq : getActiveValidatorIndices last.state (getCurrentEpoch last.state) = active
    at *
  have split := Models.stake_add_stake_sdiff
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat)
    signers.toFinset active.toFinset
  -- The active validators that did not sign are the active ones outside the signers.
  have missing : (active.filter fun index => !signers.contains index).toFinset =
      active.toFinset \ signers.toFinset := by
    ext index
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sdiff, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not]
  -- An unregistered signer is not active in the epoch of the upgrade.
  have gone : (signers.filter fun index =>
      !(getValidatorPqRegistrations pre).any (·.validatorIndex == index)).toFinset ⊆
      signers.toFinset \ active.toFinset := by
    intro index member
    rw [List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at member
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
    refine ⟨member.1, fun isActive => ?_⟩
    rw [← activeEq, mem_getActiveValidatorIndices_iff_isActiveAt] at isActive
    obtain ⟨position, now, rfl⟩ := isActive
    rw [isActiveAt_of_upgradeToPq run computed (by rw [same]; exact UInt64.le_refl _), member.2,
      Bool.or_false, same, Bool.and_eq_true, decide_eq_true_eq] at now
    exact UInt64.lt_irrefl _ now.2
  rw [missing] at absentEq
  have lower := Models.stake_mono
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat) gone
  have part := Models.stake_mono
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat)
    (Finset.sdiff_subset (s := signers.toFinset) (t := active.toFinset))
  rw [UInt64.le_iff_toNat_le] at bounded
  rw [UInt64.lt_iff_toNat_lt] at more
  omega

end EthLib.Consensus
