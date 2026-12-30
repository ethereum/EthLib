module

public import EthLib.Consensus.Proofs.DirectSafety.Identity
public import EthLib.Consensus.Proofs.Transition.TargetUpgrades

/-!
# Participation backed by attestations of the selected run

Pending records retain their full data; participation flags retain a source and target.

The epoch rotation and Altair upgrade must preserve the same accepted witnesses.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The pending attestations and the target flags of the state hold only votes of the run. -/
def ParticipationBacked {g a : ForkedBeaconState preset} (run : Run config checks g a)
    {fork : Fork} (state : BeaconState preset fork) : Prop :=
  PendingVoted run.votes state ∧ TargetFlagsVoted run.votes state

/-- The last state of a run keeps the state invariant and its justified checkpoints apart.

In the first two epochs its two justified checkpoints are equal.

Later its previous justified checkpoint is before the previous epoch.

The run starts at a genesis built from deposits. -/
theorem run_justified_separated {g a : ForkedBeaconState preset}
    (run : Run config checks g a)
    (genesis : Genesis config checks g) :
    Invariant a.state ∧ JustifiedEarly a.state ∧ JustifiedSeparated a.state := by
  induction run with
  | nil =>
    obtain ⟨hash, time, deposits, _, ok⟩ := genesis
    exact ⟨initializeBeaconStateFromEth1_invariant ok,
      JustifiedEarly.of_initializeBeaconStateFromEth1 ok,
      JustifiedSeparated.of_initializeBeaconStateFromEth1 ok⟩
  | snoc pre step ih =>
    obtain ⟨holds, early, separated⟩ := ih
    exact invariant_justified_of_chainStep holds early separated step.chainStep

private theorem votes_snoc {g a b : ForkedBeaconState preset} (run : Run config checks g a)
    (step : Step config checks a b) : run.votes ∪ step.votes ⊆ (run.snoc step).votes := by
  rintro vote (⟨before, after, selected, member, voted⟩ | voted)
  · exact ⟨before, after, selected, .earlier member step, voted⟩
  · exact ⟨a, b, step, .last run step, voted⟩

private theorem genesis_participation {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) :
    ParticipationBacked (Run.nil : Run config checks g g) g.state := by
  have before := genesis.before
  obtain ⟨_, _, _, _, ok⟩ := genesis
  constructor
  · intro _ current pending member
    rw [initializeBeaconStateFromEth1_pending ok current] at member
    simp at member
  · intro altair
    exact False.elim (Nat.not_le_of_lt before altair)

private theorem run_participation {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (genesis : Genesis config checks g) :
    ParticipationBacked run a.state := by
  induction run with
  | nil => exact genesis_participation genesis
  | @snoc middle last pre step backed =>
    -- The votes of the step join those of the run before it.
    have sub := votes_snoc pre step
    cases step with
    | slot ok =>
      obtain ⟨flags, pending⟩ := votedParticipation_advanceSlotAcross positive window apart
        (run_justified_separated pre genesis).2.1 backed.2 backed.1 ok
      exact ⟨pending.mono (fun _ voted => sub (.inl voted)),
        flags.mono (fun _ voted => sub (.inl voted))⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨flags, pending⟩ := votedParticipation_processBlock apart
        (backed.2.mono Set.subset_union_left) (backed.1.mono Set.subset_union_left)
        Set.subset_union_right blockRun.processedOk
      exact ⟨pending.mono sub, flags.mono sub⟩

/-- Each prefix of a run from genesis has participation backed by the full run. -/
theorem inherited_participation_of_bounds {g x a : ForkedBeaconState preset}
    -- A run from `g` reaches the prefix end `x`, and a run goes on from `x` to `a`.
    (shared : Run config checks g x) (tail : Run config checks x a)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g) :
    -- At `x`, the pending attestations and target flags hold votes of the whole run.
    ParticipationBacked (shared.append tail) x.state := by
  have backed := run_participation shared positive window apart genesis
  have sub : shared.votes ⊆ (shared.append tail).votes := by
    rintro vote ⟨before, after, step, member, voted⟩
    exact ⟨before, after, step, (shared.contains_append tail step).mpr (.inl member), voted⟩
  exact ⟨backed.1.mono sub, backed.2.mono sub⟩

/-- At the end of a prefix, the pending attestations and target flags hold votes of the whole run.

The run starts at a genesis built from deposits, and the preset meets the parameters. -/
theorem inherited_participation {g x a : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x a)
    (parameters : Parameters preset) (genesis : Genesis config checks g) :
    ParticipationBacked (shared.append tail) x.state :=
  inherited_participation_of_bounds shared tail parameters.slots
    (by have := parameters.roots; omega) parameters.lookahead genesis

end EthLib.Consensus.DirectSafety
