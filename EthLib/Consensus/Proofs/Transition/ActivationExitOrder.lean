module

import Batteries.Data.UInt
public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.EpochPending

/-!
# Activation before exit

Every validator in a reachable state before PQ activates no later than it exits.

It also exits no later than it can withdraw.

Before PQ, a new validator has no exit epoch.

Before PQ, an exit is only assigned to a validator whose activation epoch has passed.

Before PQ, an activation is only assigned to a validator whose exit is not yet assigned.

At every fork, each validator activates no later than it exits, or its exit has passed.

At every fork, an exit still to come belongs to a validator whose activation epoch has passed.

At every fork, an exit still to come is at least the seed lookahead and one epoch after activation.

At every fork, a slashed validator has an assigned activation epoch, and that epoch has passed.

At every fork, an activation is only assigned to a validator eligible by the finalized epoch.

At every fork, an assigned exit waits the withdrawal delay, when the two delays are ordered.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Every validator activates no later than it exits. -/
def ActivationExitOrder (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, v.activationEpoch ≤ v.exitEpoch

/-- Every validator activates no later than it exits, or its exit has passed.

This holds at every fork.

At PQ a validator can exit before it activates, and then it is never active.

Its exit is set outside the churn, by a legacy deposit or by the upgrade, at the current epoch. -/
def ActivationExitOrPassed (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, v.activationEpoch ≤ v.exitEpoch ∨ v.exitEpoch ≤ getCurrentEpoch s

namespace ActivationExitOrder

private theorem far_max (e : Epoch) : e ≤ FAR_FUTURE_EPOCH := by
  have := e.toNat_lt
  change e.toNat ≤ (FAR_FUTURE_EPOCH).toNat
  change e.toNat ≤ 18446744073709551615
  omega

private theorem exit_pending {v : Validator} (ordered : v.activationEpoch ≤ v.exitEpoch)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) : v.exitEpoch = FAR_FUTURE_EPOCH := by
  exact UInt64.le_antisymm (far_max _) (pending ▸ ordered)

/-- An assigned exit comes at least the seed lookahead and one epoch after the activation. -/
private def Gap (preset : Preset) (v : Validator) : Prop :=
  v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    v.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ v.exitEpoch.toNat

/-- Every validator with an assigned exit has the gap after its activation. -/
private def ExitGap (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Gap preset v

private theorem gap_far {v : Validator} (gap : Gap preset v)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) : v.exitEpoch = FAR_FUTURE_EPOCH := by
  refine Classical.byContradiction fun assigned => ?_
  have bound := gap assigned
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have := v.exitEpoch.toNat_lt
  rw [pending] at bound
  omega

/-- An assigned exit has the gap after the activation, or has passed by the epoch. -/
private def GapOrPassed (preset : Preset) (epoch : Epoch) (v : Validator) : Prop :=
  Gap preset v ∨ v.exitEpoch ≤ epoch

/-- Every validator has the gap after its activation, or its exit has passed. -/
private def ExitGapOrPassed (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, GapOrPassed preset (getCurrentEpoch s) v

private theorem gapOrPassed_activate {epoch : Epoch} {old v : Validator}
    (pending : old.activationEpoch = FAR_FUTURE_EPOCH) (exit : v.exitEpoch = old.exitEpoch)
    (held : GapOrPassed preset epoch old) : GapOrPassed preset epoch v := by
  rcases held with gap | passed
  · exact .inl fun assigned => (assigned (exit.trans (gap_far gap pending))).elim
  · exact .inr (exit ▸ passed)

/-- An assigned exit waits the withdrawal delay before the validator can withdraw. -/
private def Delayed (config : Config) (v : Validator) : Prop :=
  v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      v.withdrawableEpoch.toNat

/-- Every validator with an assigned exit waits the withdrawal delay. -/
private def ExitDelay (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Delayed config v

/-- A validator has no withdrawable epoch before its exit is assigned.

If it is slashed with no assigned exit, the withdrawal delay is zero. -/
private def Unassigned (config : Config) (v : Validator) : Prop :=
  (v.exitEpoch = FAR_FUTURE_EPOCH → v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∧
    (v.slashed = true → v.exitEpoch = FAR_FUTURE_EPOCH →
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 0)

/-- Every validator has no withdrawable epoch before its exit is assigned.

A slashed one has an assigned exit, unless the withdrawal delay is zero. -/
private def ExitUnassigned (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Unassigned config v

/-- A validator has no withdrawable epoch before its exit is assigned.

After that, if it is not slashed, it can withdraw at most the withdrawal delay after its exit. -/
private def Upper (config : Config) (v : Validator) : Prop :=
  (v.exitEpoch = FAR_FUTURE_EPOCH → v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∧
    (v.slashed = false → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.withdrawableEpoch.toNat ≤
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)

/-- Every validator has no withdrawable epoch before its exit is assigned.

After that, every validator that is not slashed meets the delay bound. -/
private def ExitUpper (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Upper config v

/-- An assigned exit comes from a validator whose activation epoch the epoch has reached.

A slashed validator has an assigned activation epoch that the epoch has reached. -/
private def Reached (epoch : Epoch) (v : Validator) : Prop :=
  (v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ epoch) ∧
    (v.slashed = true → v.activationEpoch ≤ epoch ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH)

/-- Every validator with an assigned exit has reached its activation epoch.

So has every slashed validator, whose activation epoch is assigned. -/
private def Activated (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Reached (getCurrentEpoch s) v

/-- A validator with an exit still to come has reached its activation epoch.

A slashed validator has an assigned activation epoch that the epoch has reached. -/
private def ReachedOrPassed (epoch : Epoch) (v : Validator) : Prop :=
  (v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ epoch ∨ v.exitEpoch ≤ epoch) ∧
    (v.slashed = true → v.activationEpoch ≤ epoch ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH)

/-- Every validator with an exit still to come has reached its activation epoch.

So has every slashed validator, whose activation epoch is assigned. -/
private def ActivatedOrPassed (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, ReachedOrPassed (getCurrentEpoch s) v

/-- Every validator with an assigned activation was eligible by the finalized epoch. -/
private def Eligible (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    v.activationEligibilityEpoch ≤ s.finalizedCheckpoint.epoch

/-- A write of one validator keeps its eligibility below the bound, if it was below it. -/
private abbrev EligibleStep (bound : Epoch) (old v : Validator) : Prop :=
  (old.activationEpoch ≠ FAR_FUTURE_EPOCH → old.activationEligibilityEpoch ≤ bound) →
    v.activationEpoch ≠ FAR_FUTURE_EPOCH → v.activationEligibilityEpoch ≤ bound

/-- A step after which the ten properties hold.

Each holds after it whenever it held before, and the step never lowers the finalized epoch.

It keeps the eligibility, the unassigned withdrawals and the finalized epoch at every fork.

When the second guard holds, the withdrawal delay needs two facts before the step.

They are the ordered delays and the unassigned withdrawals.

The rest, except the last three, needs the first guard.

The first guard is false at PQ, where a validator without a PQ registration exits at the fork.

The second guard holds for a step that reaches PQ, and is false before PQ.

The activated validators need the gap before the step.

An activation is only assigned to a validator whose exit is not yet assigned, or has passed.

The last three properties allow an exit that has passed, and hold at every fork. -/
private structure Kept (full delayed : Prop) (config : Config) {f g : Fork}
    (s : BeaconState preset f) (t : BeaconState preset g) : Prop where
  order : full → ActivationExitOrder s → ActivationExitOrder t
  delay : (delayed → config.WithdrawalDelaysOrdered ∧ ExitUnassigned config s) →
    ExitDelay config s → ExitDelay config t
  gap : full → ExitGap s → ExitGap t
  fin : s.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch
  eligible : Eligible s → Eligible t
  upper : full → ExitUpper config s → ExitUpper config t
  activated : full → ExitGap s → Activated s → Activated t
  unassigned : ExitUnassigned config s → ExitUnassigned config t
  orPassed : ActivationExitOrPassed s → ActivationExitOrPassed t
  activatedOrPassed : ActivatedOrPassed s → ActivatedOrPassed t
  gapOrPassed : ExitGapOrPassed s → ExitGapOrPassed t

private theorem eligibleStep_queue {bound : Epoch} {old : Validator} (epoch : Epoch)
    (queued : old.activationEligibilityEpoch = FAR_FUTURE_EPOCH) :
    EligibleStep bound old { old with activationEligibilityEpoch := epoch } := by
  intro held assigned
  have below := held assigned
  rw [queued] at below
  exact UInt64.le_trans (far_max epoch) below

private theorem addValidator_keeps {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei}
    {extras : DepositExtras}
    (ok : addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after) :
    after.slot = state.slot ∧ after.finalizedCheckpoint = state.finalizedCheckpoint := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
  exact ⟨rfl, rfl⟩

namespace Kept

variable {full delayed : Prop}

private theorem refl (s : BeaconState preset fork) : Kept full delayed config s s :=
  ⟨fun _ => id, fun _ => id, fun _ => id, UInt64.le_refl _, id, fun _ => id, fun _ _ h => h, id,
    id, id, id⟩

private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : Kept full delayed config s t)
    (two : Kept full delayed config t u) :
    Kept full delayed config s u := ⟨fun f => two.1 f ∘ one.1 f,
      fun g => two.delay (fun d => ⟨(g d).1, one.unassigned (g d).2⟩) ∘ one.delay g,
      fun f => two.3 f ∘ one.3 f, UInt64.le_trans one.fin two.fin, two.eligible ∘ one.eligible,
      fun f => two.upper f ∘ one.upper f,
      fun f g h => two.activated f (one.gap f g) (one.activated f g h),
      two.unassigned ∘ one.unassigned, two.orPassed ∘ one.orPassed,
      two.activatedOrPassed ∘ one.activatedOrPassed, two.gapOrPassed ∘ one.gapOrPassed⟩

private theorem of_data_le {g : Fork} {t : BeaconState preset g}
    (same : t.validators.data = state.validators.data)
    (finalized : state.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch)
    (epoch : getCurrentEpoch state ≤ getCurrentEpoch t) : Kept full delayed config state t :=
  ⟨fun _ h v member => h v (same ▸ member), fun _ h v member => h v (same ▸ member),
    fun _ h v member => h v (same ▸ member), finalized,
    fun h v member assigned => UInt64.le_trans (h v (same ▸ member) assigned) finalized,
    fun _ h v member => h v (same ▸ member),
    fun _ _ h v member => ⟨fun assigned => UInt64.le_trans ((h v (same ▸ member)).1 assigned) epoch,
      fun slashed => ⟨UInt64.le_trans ((h v (same ▸ member)).2 slashed).1 epoch,
        ((h v (same ▸ member)).2 slashed).2⟩⟩,
    fun h v member => h v (same ▸ member),
    fun h v member => (h v (same ▸ member)).imp id (UInt64.le_trans · epoch),
    fun h v member => ⟨fun assigned => ((h v (same ▸ member)).1 assigned).imp
        (UInt64.le_trans · epoch) (UInt64.le_trans · epoch),
      fun slashed => ⟨UInt64.le_trans ((h v (same ▸ member)).2 slashed).1 epoch,
        ((h v (same ▸ member)).2 slashed).2⟩⟩,
    fun h v member => Or.imp id (UInt64.le_trans · epoch) (h v (same ▸ member))⟩

private theorem of_data {g : Fork} {t : BeaconState preset g}
    (same : t.validators.data = state.validators.data := by rfl)
    (finalized : t.finalizedCheckpoint = state.finalizedCheckpoint := by rfl)
    (slot : t.slot = state.slot := by rfl) : Kept full delayed config state t :=
  of_data_le same (by rw [finalized]; exact UInt64.le_refl _)
    (by simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _)

private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s a t, step s a = .ok t → Kept full delayed config s t) {xs : List α}
    (ok : xs.foldlM step state = .ok after) : Kept full delayed config state after :=
  foldlM_ok_rel (Kept full delayed config) refl trans keeps ok

private theorem setValidatorAt {i : Nat} {old v : Validator}
    -- The validator `old` is at `i` in `state`.
    (found : getValidatorAt state i = .ok old)
    -- Writing `v` at `i` gives `after`.
    (set : state.setValidatorAt i v = .ok after)
    -- If `old` activates no later than it exits, so does `v`.
    (keeps : old.activationEpoch ≤ old.exitEpoch → v.activationEpoch ≤ v.exitEpoch)
    -- If `old` waits the withdrawal delay after an assigned exit, so does `v`.
    (delays : Delayed config old → Delayed config v)
    -- If `old` has the gap between activation and an assigned exit, so does `v`.
    (gaps : Gap preset old → Gap preset v)
    -- If `old` with an assigned activation was eligible by the finalized epoch, so is `v`.
    (eligibles : EligibleStep state.finalizedCheckpoint.epoch old v)
    -- If `old` meets the upper bound on its withdrawable epoch, so does `v`.
    (uppers : Upper config old → Upper config v := by unfold Upper; exact id)
    -- Given the gap, if `old` has reached its activation epoch where needed, so has `v`.
    (reaches : Gap preset old → Reached (getCurrentEpoch state) old →
      Reached (getCurrentEpoch state) v := by unfold Reached; exact fun _ => id)
    (unassigns : Unassigned config old → Unassigned config v := by unfold Unassigned; exact id)
    (settles : old.activationEpoch ≤ old.exitEpoch ∨ old.exitEpoch ≤ getCurrentEpoch state →
      v.activationEpoch ≤ v.exitEpoch ∨ v.exitEpoch ≤ getCurrentEpoch state := by exact id)
    (reachesOrPassed : ReachedOrPassed (getCurrentEpoch state) old →
      ReachedOrPassed (getCurrentEpoch state) v := by unfold ReachedOrPassed; exact id)
    (keepsGapOrPassed : GapOrPassed preset (getCurrentEpoch state) old →
      GapOrPassed preset (getCurrentEpoch state) v := by unfold GapOrPassed Gap; exact id) :
    -- The step from `state` to `after` keeps the six properties.
    Kept full delayed config state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  have mem := oldEq ▸ Array.getElem_mem inside
  refine ⟨fun _ h w member => ?_, fun _ h w member => ?_, fun _ h w member => ?_,
    UInt64.le_refl _, fun h w member => ?_, fun _ h w member => ?_, fun _ g h w member => ?_,
    fun h w member => ?_, fun h w member => ?_, fun h w member => ?_, fun h w member => ?_⟩ <;>
    simp only [BeaconState.putValidator, RootedForkList.data_set] at member <;>
    rcases Array.mem_or_eq_of_mem_set member with member | rfl
  · exact h w member
  · exact keeps (h old mem)
  · exact h w member
  · exact delays (h old mem)
  · exact h w member
  · exact gaps (h old mem)
  · exact h w member
  · exact eligibles (h old mem)
  · exact h w member
  · exact uppers (h old mem)
  · exact h w member
  · exact reaches (g old mem) (h old mem)
  · exact h w member
  · exact unassigns (h old mem)
  · exact h w member
  · exact settles (h old mem)
  · exact h w member
  · exact reachesOrPassed (h old mem)
  · exact h w member
  · exact keepsGapOrPassed (h old mem)

private theorem setValidator {i : ValidatorIndex} {old v : Validator}
    -- The validator `old` is at `i` in `state`.
    (found : getValidator state i = .ok old)
    -- Writing `v` at `i` gives `after`.
    (set : state.setValidator i v = .ok after)
    -- If `old` activates no later than it exits, so does `v`.
    (keeps : old.activationEpoch ≤ old.exitEpoch → v.activationEpoch ≤ v.exitEpoch)
    -- If `old` waits the withdrawal delay after an assigned exit, so does `v`.
    (delays : Delayed config old → Delayed config v)
    -- If `old` has the gap between activation and an assigned exit, so does `v`.
    (gaps : Gap preset old → Gap preset v)
    -- If `old` with an assigned activation was eligible by the finalized epoch, so is `v`.
    (eligibles : EligibleStep state.finalizedCheckpoint.epoch old v)
    -- If `old` meets the upper bound on its withdrawable epoch, so does `v`.
    (uppers : Upper config old → Upper config v := by unfold Upper; exact id)
    -- Given the gap, if `old` has reached its activation epoch where needed, so has `v`.
    (reaches : Gap preset old → Reached (getCurrentEpoch state) old →
      Reached (getCurrentEpoch state) v := by unfold Reached; exact fun _ => id)
    (unassigns : Unassigned config old → Unassigned config v := by unfold Unassigned; exact id)
    (settles : old.activationEpoch ≤ old.exitEpoch ∨ old.exitEpoch ≤ getCurrentEpoch state →
      v.activationEpoch ≤ v.exitEpoch ∨ v.exitEpoch ≤ getCurrentEpoch state := by exact id)
    (reachesOrPassed : ReachedOrPassed (getCurrentEpoch state) old →
      ReachedOrPassed (getCurrentEpoch state) v := by unfold ReachedOrPassed; exact id)
    (keepsGapOrPassed : GapOrPassed preset (getCurrentEpoch state) old →
      GapOrPassed preset (getCurrentEpoch state) v := by unfold GapOrPassed Gap; exact id) :
    -- The step from `state` to `after` keeps the six properties.
    Kept full delayed config state after :=
  setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) keeps delays gaps eligibles uppers reaches
    unassigns settles reachesOrPassed keepsGapOrPassed

/-- A new validator without an activation keeps the eligibility at every fork.

It keeps the withdrawal delay and the unassigned withdrawals when it has them.

Under the guard it has no exit and no withdrawable epoch either, and keeps the rest. -/
private theorem append {v : Validator}
    -- The registry of `after` is that of `state` with `v` appended.
    (added : after.validators.data = state.validators.data.push v)
    -- The new validator has no assigned exit.
    (pending : full → v.exitEpoch = FAR_FUTURE_EPOCH)
    -- The new validator has no assigned activation.
    (unassigned : v.activationEpoch = FAR_FUTURE_EPOCH)
    -- The finalized checkpoint stays.
    (finalized : after.finalizedCheckpoint = state.finalizedCheckpoint)
    -- The slot stays.
    (slot : after.slot = state.slot)
    (waits : Delayed config v) (withdraws : Unassigned config v)
    -- The new validator has no withdrawable epoch.
    (unwithdrawable : full → v.withdrawableEpoch = FAR_FUTURE_EPOCH := by exact fun _ => rfl)
    -- The new validator is not slashed.
    (unslashed : v.slashed = false := by rfl)
    (settled : v.exitEpoch = FAR_FUTURE_EPOCH ∨ v.exitEpoch ≤ getCurrentEpoch state :=
      by exact .inl rfl) :
    -- The step from `state` to `after` keeps the six properties.
    Kept full delayed config state after := by
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  refine ⟨fun f h w member => ?_, fun _ h w member => ?_, fun f h w member => ?_,
    by rw [finalized]; exact UInt64.le_refl _, fun h w member => ?_, fun f h w member => ?_,
    fun f _ h w member => ?_, fun h w member => ?_, fun h w member => ?_,
    fun h w member => ?_, fun h w member => ?_⟩ <;>
    rw [added] at member <;> rcases Array.mem_push.mp member with member | rfl
  · exact h w member
  · rw [pending f]; exact far_max _
  · exact h w member
  · exact waits
  · exact h w member
  · exact fun assigned => absurd (pending f) assigned
  · rw [finalized]; exact h w member
  · exact fun assigned => absurd unassigned assigned
  · exact h w member
  · exact ⟨fun _ => unwithdrawable f, fun _ assigned => absurd (pending f) assigned⟩
  · have : getCurrentEpoch after = getCurrentEpoch state := by simp only [getCurrentEpoch, slot]
    rw [this]; exact h w member
  · exact ⟨fun assigned => absurd (pending f) assigned,
      fun slashed => by simp [unslashed] at slashed⟩
  · exact h w member
  · exact withdraws
  · rw [epoch]; exact h w member
  · -- The new validator has no exit, or one that has passed.
    rw [epoch]
    exact settled.imp (fun far => by rw [far]; exact far_max _) id
  · rw [epoch]; exact h w member
  · rw [epoch]
    exact ⟨fun assigned => .inr (settled.resolve_left assigned),
      fun slashed => by simp [unslashed] at slashed⟩
  · rw [epoch]; exact h w member
  · rw [epoch]
    exact settled.imp (fun far assigned => absurd far assigned) id

private theorem initiateValidatorExit {i : ValidatorIndex} {v : Validator}
    (found : getValidator state i = .ok v)
    (assigned : v.activationEpoch ≤ getCurrentEpoch state)
    (ok : Consensus.initiateValidatorExit config state i = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨old, read, unchanged | ⟨_, queued, exited, withdrawal, queue, delayedOk, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact refl _
  · have equal := Except.ok.inj (read.symm.trans found)
    have same := (exitQueue_validators_removed queue).1
    have newGap : Gap preset { old with exitEpoch := exited, withdrawableEpoch := withdrawal } := by
      intro _
      have later := exitQueue_lt_removed queue
      have bound := UInt64.le_iff_toNat_le.mp assigned
      change old.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ exited.toNat
      rw [equal]
      omega
    have removed : Kept full delayed config state (removeValidatorPqRegistration state i) :=
      of_data (state := state)
    exact removed.trans <| (of_data (congrArg (·.data) same)
      (frame_exitEpochAndUpdateChurnAtFork queue).finalized
      (frame_exitEpochAndUpdateChurnAtFork queue).slot).trans <|
      setValidator (config := config) ((getValidator_of_validators_eq same i).trans read) set
        (fun _ => by
          have later := exitQueue_lt_removed queue
          have bound := UInt64.le_iff_toNat_le.mp assigned
          change old.activationEpoch.toNat ≤ UInt64.toNat _
          rw [equal]
          dsimp only at *
          omega)
        -- The new exit waits exactly the withdrawal delay.
        (fun _ _ => by
          have sum := (Uint64.addChecked_ok_iff.mp delayedOk).2
          dsimp only
          omega)
        -- The new exit is beyond the seed lookahead of the current epoch.
        (fun _ => newGap)
        (fun held => held)
        -- The new exit leaves the withdrawable epoch exactly the delay after it.
        (fun _ => by
          have sum := (Uint64.addChecked_ok_iff.mp delayedOk).2
          have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
          have below := (Uint64.addChecked_ok_iff.mp delayedOk).1
          refine ⟨fun exitFar => UInt64.toNat_inj.mp ?_, fun _ _ => ?_⟩
          · have exitNat := congrArg UInt64.toNat exitFar
            dsimp only at *
            omega
          · dsimp only at *
            omega)
        -- The new exit starts from a validator that the epoch has reached.
        (fun _ held => ⟨fun _ => by
          subst equal
          simp only [getCurrentEpoch, (frame_exitEpochAndUpdateChurnAtFork queue).slot]
          exact assigned, held.2⟩)
        -- The new exit is the largest epoch only with a zero delay, and then so is the withdrawal.
        (fun _ => by
          have sum := (Uint64.addChecked_ok_iff.mp delayedOk).2
          have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
          have below := (Uint64.addChecked_ok_iff.mp delayedOk).1
          refine ⟨fun exitFar => UInt64.toNat_inj.mp ?_, fun _ exitFar => ?_⟩ <;>
            have exitNat := congrArg UInt64.toNat exitFar <;>
            dsimp only at * <;>
            omega)
        (settles := fun _ => .inl (by
          have later := exitQueue_lt_removed queue
          have bound := UInt64.le_iff_toNat_le.mp assigned
          change old.activationEpoch.toNat ≤ UInt64.toNat _
          rw [equal]
          dsimp only at *
          omega))
        (reachesOrPassed := fun held => ⟨fun _ => .inl (by
          subst equal
          simp only [getCurrentEpoch, (frame_exitEpochAndUpdateChurnAtFork queue).slot]
          exact assigned), held.2⟩)
        (keepsGapOrPassed := fun _ => .inl newGap)

private theorem increaseBalance {i : ValidatorIndex} {amount : Gwei}
    (ok : Consensus.increaseBalance state i amount = .ok after) :
    Kept full delayed config state after :=
  of_data (congrArg (·.data) (increaseBalance_validators ok)) (frame_increaseBalance ok).finalized
    (frame_increaseBalance ok).slot

private theorem decreaseBalance {i : ValidatorIndex} {amount : Gwei}
    (ok : Consensus.decreaseBalance state i amount = .ok after) :
    Kept full delayed config state after :=
  of_data (congrArg (·.data) (decreaseBalance_validators ok)) (frame_decreaseBalance ok).finalized
    (frame_decreaseBalance ok).slot

/-- Starting an exit keeps the activation epoch of the exiting validator. -/
private theorem initiateValidatorExit_activation {i : ValidatorIndex} {v w : Validator}
    (found : getValidator state i = .ok v)
    (ok : Consensus.initiateValidatorExit config state i = .ok after)
    (read : getValidator after i = .ok w) : w.activationEpoch = v.activationEpoch := by
  obtain ⟨old, first, ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, set⟩⟩ := initiateValidatorExit_ok ok
  · rw [found] at read
    cases read
    rfl
  · obtain rfl := Except.ok.inj (first.symm.trans found)
    obtain rfl := Except.ok.inj ((getValidator_setValidator_self set).symm.trans read)
    rfl

/-- After an exit starts, the exit is assigned, unless the withdrawal delay is zero. -/
private theorem initiateValidatorExit_assigned {i : ValidatorIndex} {w : Validator}
    (ok : Consensus.initiateValidatorExit config state i = .ok after)
    (read : getValidator after i = .ok w) :
    w.exitEpoch ≠ FAR_FUTURE_EPOCH ∨ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 0 := by
  obtain ⟨old, first, ⟨started, rfl⟩ | ⟨_, _, exit, _, _, delayed, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [first] at read
    cases read
    exact .inl started
  · obtain rfl := Except.ok.inj ((getValidator_setValidator_self set).symm.trans read)
    -- The sum of the new exit and the delay fits 64 bits.
    have below := (Uint64.addChecked_ok_iff.mp delayed).1
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    refine Classical.or_iff_not_imp_left.mpr fun largest => ?_
    have exitNat := congrArg UInt64.toNat (Classical.not_not.mp largest)
    dsimp only at *
    omega

private theorem slashValidator {i : ValidatorIndex} {v : Validator}
    {whistleblower : Option ValidatorIndex}
    (found : getValidator state i = .ok v)
    (assigned : v.activationEpoch ≤ getCurrentEpoch state)
    (finite : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : Consensus.slashValidator config state i whistleblower = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  -- The slashed validator keeps the activation epoch it had before its exit.
  have same := initiateValidatorExit_activation found run.exitedOk run.validatorOk
  have epoch : getCurrentEpoch run.exited = getCurrentEpoch state := by
    simp only [getCurrentEpoch, (frame_initiateValidatorExit run.exitedOk).slot]
  have first := (initiateValidatorExit (full := full) (delayed := delayed) found assigned
    run.exitedOk).trans
    (setValidator (config := config) run.validatorOk run.markedOk (fun h => h) (fun h assigned => by
      -- Slashing only raises the withdrawable epoch.
      refine Nat.le_trans (h assigned) (UInt64.le_iff_toNat_le.mp ?_)
      rw [UInt64.max_def]
      split
      · assumption
      · exact UInt64.le_refl _) (fun g => g) (fun held => held)
      (fun held => ⟨fun far => by
        -- An unassigned exit keeps the largest withdrawable epoch.
        rw [held.1 far, UInt64.max_def]
        split
        · exact UInt64.le_antisymm (far_max _) (by assumption)
        · rfl,
        -- The slashed validator is out of reach of the bound.
        fun unslashed => by simp at unslashed⟩)
      (fun _ held => ⟨held.1, fun _ => ⟨by rw [epoch]; exact same ▸ assigned, same ▸ finite⟩⟩)
      (fun held => ⟨fun far => by
        -- An unassigned exit keeps the largest withdrawable epoch.
        rw [held.1 far, UInt64.max_def]
        split
        · exact UInt64.le_antisymm (far_max _) (by assumption)
        · rfl,
        -- The exit has just started, so it is assigned unless the delay is zero.
        fun _ far => (initiateValidatorExit_assigned run.exitedOk run.validatorOk).resolve_left
          (· far)⟩)
      (reachesOrPassed := fun held =>
        ⟨held.1, fun _ => ⟨by rw [epoch]; exact same ▸ assigned, same ▸ finite⟩⟩))
  have second := (of_data (full := full) (delayed := delayed) (config := config)
    (state := run.marked)
    (t := { run.marked with slashings := run.slashings })).trans
    ((decreaseBalance run.loweredOk).trans
      ((increaseBalance run.raisedOk).trans (increaseBalance run.whistleblowerPaidOk)))
  apply (first.trans second).trans
  rw [run.result_writes]
  exact of_data

private theorem processProposerSlashing {slashing : ProposerSlashing _}
    (ok : Consensus.processProposerSlashing config checks state slashing = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  exact slashValidator run.proposerOk (activationLe_of_slashable run.slashable)
    (Internal.assigned_of_slashable run.slashable) (slashValidator_of_processProposerSlashing ok)

private theorem slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (ok : Consensus.slashIfSlashable config step index = .ok next) :
    Kept full delayed config step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  refine run.result_of slashedAny (refl _) fun _ slashable slashed =>
    slashValidator run.validatorOk (activationLe_of_slashable slashable)
      (Internal.assigned_of_slashable slashable) slashed

private theorem processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (ok : Consensus.processAttesterSlashing config checks state slashing = .ok after) :
    Kept full delayed config state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_ok_invariant (fun step => Kept full delayed config state step.1)
    (fun _ _ _ before ok => before.trans (slashIfSlashable ok))
    (show Kept full delayed config state (state, false).1 from refl state) folded

private theorem processVoluntaryExit {signed : SignedVoluntaryExit}
    (ok : Consensus.processVoluntaryExit config checks state signed = .ok after) :
    Kept full delayed config state after := by
  unfold Consensus.processVoluntaryExit at ok
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at ok
  obtain ⟨v, found, _, active, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exited⟩ := ok
  exact initiateValidatorExit found (activationLe_of_active active) exited

/-- The validator of a pending deposit waits the withdrawal delay after an assigned exit.

It has no withdrawable epoch before its exit is assigned, and it is not slashed.

This holds at every fork, PQ included, where a legacy deposit exits at once. -/
private theorem deposit_withdrawals {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (deposit : PendingDeposit) :
    Delayed config (getValidatorFromDeposit preset fork pubkey credentials amount
        (depositExtras config state deposit)) ∧
      Unassigned config (getValidatorFromDeposit preset fork pubkey credentials amount
        (depositExtras config state deposit)) := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The validator takes its exit and withdrawable epochs from the extras, and is not slashed.
  change (_ ≠ FAR_FUTURE_EPOCH → _) ∧ (_ ∧ ((false : Bool) = true → _))
  simp only [getValidatorFromDeposit]
  refine ⟨?_, ?_, nofun⟩ <;>
    rcases depositExtras_cases (config := config) (state := state) deposit with
      ⟨exit, withdrawable⟩ | ⟨-, -, exit, withdrawable⟩
  · exact fun assigned => absurd exit assigned
  · intro _
    rw [exit, withdrawable]
  · exact fun _ => withdrawable
  · -- An exit at the largest epoch fits 64 bits only with a zero delay.
    intro largest
    have bound := (depositExtras config state deposit).withdrawableEpoch.toNat_lt
    rw [exit] at largest
    have epoch := congrArg UInt64.toNat largest
    apply UInt64.toNat_inj.mp
    change UInt64.toNat _ = 2 ^ 64 - 1 at epoch ⊢
    change _ < 2 ^ 64 at bound
    omega

/-- A pending deposit keeps the eligibility, the withdrawal delay and the unassigned withdrawals.

It does so at every fork, and keeps the rest under a guard before PQ. -/
private theorem applyPendingDeposit {deposit : PendingDeposit} (early : full → fork < .pq)
    (ok : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    Kept full delayed config state after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨_, ok⟩
  · exact refl _
  · exact increaseBalance ok
  · -- The new validator never activates; before PQ it does not exit either.
    exact append (addValidatorToRegistry_validators_eq_push ok)
      (fun f => by simp only [getValidatorFromDeposit, depositExtras_of_lt_pq (early f)]; rfl) rfl
      (addValidator_keeps ok).2 (addValidator_keeps ok).1 (deposit_withdrawals _).1
      (deposit_withdrawals _).2
      (fun f => by simp only [getValidatorFromDeposit, depositExtras_of_lt_pq (early f)]; rfl)
      (settled := by
        -- At PQ a legacy deposit exits at the current epoch.
        simp only [getValidatorFromDeposit]
        rcases depositExtras_cases (config := config) (state := state) deposit with
          ⟨exit, -⟩ | ⟨-, -, exit, -⟩
        · exact .inl exit
        · exact .inr (by rw [exit]; exact UInt64.le_refl _))

private theorem applyDeposit {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : BLSSignature}
    (ok : Consensus.applyDeposit config checks state pubkey credentials amount signature =
      .ok after) : Kept full delayed config state after := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨before, ok⟩
  · exact refl _
  · exact of_data
  · exact (append (addValidatorToRegistry_validators_eq_push added) (fun _ => rfl) rfl
      (addValidator_keeps added).2 (addValidator_keeps added).1
      (fun assigned => (assigned rfl).elim)
      ⟨fun _ => rfl, nofun⟩).trans of_data
  · exact applyPendingDeposit (fun _ => Nat.lt_trans before (by decide)) ok

private theorem processDeposit {before : fork < .hegota} {deposit : Deposit}
    (ok : Consensus.processDeposit config checks before state deposit = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact (of_data (state := state)
    (t := { state with eth1DepositIndex := fun _ => next })).trans (applyDeposit credited)

private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : Consensus.processBlsToExecutionChange config checks state signed = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have set := run.nextOk
  exact setValidator (config := config) found set id (by unfold Delayed; exact id)
    (by unfold Gap; exact id) (fun held => held)

private theorem queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.queueExcessActiveBalance state electra index = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact of_data

private theorem switchToCompoundingValidator {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.switchToCompoundingValidator state electra index = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  exact (setValidator (config := config) run.validatorOk run.switchedOk id id id
    (fun held => held)).trans (queueExcessActiveBalance run.queuedOk)

private theorem processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : Consensus.processWithdrawalRequest config state electra request = .ok after) :
    Kept full delayed config state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, accepted, exited⟩ |
    ⟨_, _, _, requested, withdrawn⟩
  · exact refl _
  · exact initiateValidatorExit (config := config) (getValidator_eq_ok_iff.mpr accepted.found)
      (activationLe_of_active (isActiveValidator_of_canRequestWithdrawal accepted.allowed)) exited
  · have inside := requested.lt_size
    exact of_data (congrArg (·.data) (requestPartialWithdrawal_kept withdrawn).1)
      (frame_requestPartialWithdrawal inside withdrawn).finalized
      (frame_requestPartialWithdrawal inside withdrawn).slot

private theorem processVoluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : Consensus.processVoluntaryExitRequest config state pq request = .ok after) :
    Kept full delayed config state after := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, accepted, exited⟩
  · exact refl _
  · exact initiateValidatorExit (config := config) (getValidator_eq_ok_iff.mpr accepted.found)
      (activationLe_of_active (isActiveValidator_of_canRequestWithdrawal accepted.allowed)) exited

private theorem queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (assigned : source.activationEpoch ≤ getCurrentEpoch state)
    (ok : Consensus.queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : Kept full delayed config state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have churnOk := run.churned
  have newGap : Gap preset { source with
      exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal } := by
    intro _
    have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
    have bound := UInt64.le_iff_toNat_le.mp assigned
    change source.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      run.churn.epoch.toNat
    omega
  exact (of_data (config := config) (state := state) (t := run.churn.result.1) rfl).trans <|
    (setValidator (config := config) (old := source)
      (getValidator_eq_ok_iff.mpr (by simpa using found)) run.writtenOk (fun _ => by
      have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
      have bound := UInt64.le_iff_toNat_le.mp assigned
      change source.activationEpoch.toNat ≤ UInt64.toNat _
      dsimp only at *
      omega)
      -- The source's new exit waits exactly the withdrawal delay.
      (fun _ _ => by
        have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
        dsimp only at *
        omega)
      -- The source's new exit is beyond the seed lookahead of the current epoch.
      (fun _ => newGap)
      (fun held => held)
      -- The source's new exit leaves the withdrawable epoch exactly the delay after it.
      (fun _ => by
        have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
        have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        have below := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).1
        refine ⟨fun exitFar => UInt64.toNat_inj.mp ?_, fun _ _ => ?_⟩
        · have exitNat := congrArg UInt64.toNat exitFar
          dsimp only at *
          omega
        · dsimp only at *
          omega)
      -- The source's new exit starts from a validator that the epoch has reached.
      (fun _ held => ⟨fun _ => assigned, held.2⟩)
      -- The new exit is the largest epoch only with a zero delay, and then so is the withdrawal.
      (fun _ => by
        have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
        have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        have below := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).1
        refine ⟨fun exitFar => UInt64.toNat_inj.mp ?_, fun _ exitFar => ?_⟩ <;>
          have exitNat := congrArg UInt64.toNat exitFar <;>
          dsimp only at * <;>
          omega)
      (settles := fun _ => .inl (by
        have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
        have bound := UInt64.le_iff_toNat_le.mp assigned
        change source.activationEpoch.toNat ≤ UInt64.toNat _
        dsimp only at *
        omega))
      (reachesOrPassed := fun held => ⟨fun _ => .inl assigned, held.2⟩)
      (keepsGapOrPassed := fun _ => .inl newGap)).trans of_data

private theorem processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : Consensus.processConsolidationRequest config state electra request = .ok after) :
    Kept full delayed config state after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact refl _
  · exact switchToCompoundingValidator switched
  -- The source is active, so its activation epoch is at most the current one.
  · exact queueConsolidation accepted.sourceAt (activationLe_of_active accepted.sourceActive) queued

private theorem processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : Consensus.processDepositRequest state electra request = .ok after) :
    Kept full delayed config state after :=
  of_data (congrArg (·.data) (validators_processDepositRequest ok))
    (frame_processDepositRequest ok).finalized (frame_processDepositRequest ok).slot

private theorem processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : Consensus.processExecutionRequests config state body electra = .ok after) :
    Kept full delayed config state after := by
  simp only [Consensus.processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  exact (foldlM (fun _ _ _ ok => processDepositRequest ok) deposits).trans <|
    (foldlM (fun _ _ _ ok => processWithdrawalRequest ok) withdrawals).trans
      (foldlM (fun _ _ _ ok => processConsolidationRequest ok) consolidations)

private theorem genesisDeposit {before : fork < .hegota} {leaves : Array DepositData}
    {entry : Deposit × Nat}
    (ok : Consensus.genesisDeposit config checks before leaves state entry = .ok after) :
    Kept full delayed config state after := by
  simp only [Consensus.genesisDeposit, bind_ok_iff] at ok
  obtain ⟨root, _, deposited⟩ := ok
  exact (of_data (state := state)
    (t := { state with
      eth1Data := fun _ => { state.eth1Data before with depositRoot := root } })).trans
    (processDeposit deposited)

private theorem activateAtGenesis {index : Nat}
    (ok : Consensus.activateAtGenesis state index = .ok after) :
    Kept full delayed config state after := by
  simp only [Consensus.activateAtGenesis, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, _, _, set⟩ := ok
  apply setValidatorAt found set (uppers := by split <;> exact id)
    (unassigns := by split <;> exact id)
    (keepsGapOrPassed := by
      split
      · intro held
        exact Or.imp (fun gap assigned => by
          have bound := gap assigned
          change 0 + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ v.exitEpoch.toNat
          omega) id held
      · exact id)
    (settles := by
      split
      · intro _; left; change (0 : UInt64) ≤ _; exact UInt64.zero_le
      · exact id)
    (reachesOrPassed := by
      split
      · intro _
        have zero : (0 : UInt64) ≤ getCurrentEpoch state := UInt64.zero_le
        exact ⟨fun _ => .inl zero, fun _ => ⟨zero, show GENESIS_EPOCH ≠ FAR_FUTURE_EPOCH by decide⟩⟩
      · exact id)
    (reaches := by
      split
      · intro _ _
        have zero : (0 : UInt64) ≤ getCurrentEpoch state := UInt64.zero_le
        exact ⟨fun _ => zero, fun _ => ⟨zero, show GENESIS_EPOCH ≠ FAR_FUTURE_EPOCH by decide⟩⟩
      · exact fun _ => id)
  · split
    · intro _; change (0 : UInt64) ≤ _; exact UInt64.zero_le
    · exact id
  · split <;> exact id
  · split
    · intro gap assigned
      have bound := gap assigned
      dsimp only at *
      change 0 + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ _
      omega
    · exact id
  · split
    · intro _ _; change (0 : UInt64) ≤ _; exact UInt64.zero_le
    · exact id

private theorem updateRegistryEntry {index : Nat}
    (ok : Consensus.updateRegistryEntry config state index = .ok after) :
    Kept full delayed config state after := by
  simp only [Consensus.updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, queued, queuedOk, marked, markedOk, ok⟩ := ok
  have epochs : queued.activationEpoch = v.activationEpoch ∧ queued.exitEpoch = v.exitEpoch ∧
      queued.withdrawableEpoch = v.withdrawableEpoch ∧
      queued.slashed = v.slashed := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    exact ⟨rfl, rfl, rfl, rfl⟩
  have eligibles : EligibleStep state.finalizedCheckpoint.epoch v queued := by
    obtain ⟨epoch, rfl, -, kept⟩ := queueForActivation_ok queuedOk
    cases queue : isEligibleForActivationQueue preset fork v
    · rw [kept queue]
      exact fun held => held
    · simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
      exact eligibleStep_queue _ queue.1
  have first := setValidatorAt (full := full) (delayed := delayed) (config := config) found markedOk
    (by simpa only [epochs.1, epochs.2.1] using id)
    (by simpa only [Delayed, epochs.2.1, epochs.2.2.1] using id)
    (by simpa only [Gap, epochs.1, epochs.2.1] using id) eligibles
    (by simpa only [Upper, epochs.2.1, epochs.2.2.1, epochs.2.2.2] using id)
    (by simpa only [Reached, epochs.1, epochs.2.1, epochs.2.2.2] using fun _ => id)
    (by simpa only [Unassigned, epochs.2.1, epochs.2.2.1, epochs.2.2.2] using id)
    (by simpa only [epochs.1, epochs.2.1] using id)
    (by simpa only [ReachedOrPassed, epochs.1, epochs.2.1, epochs.2.2.2] using id)
    (by simpa only [GapOrPassed, Gap, epochs.1, epochs.2.1] using id)
  split at ok
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, converted, exited⟩ := ok
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    have set : state.setValidator i queued = .ok marked := by
      simpa [setValidator_eq_setValidatorAt, indexEq] using markedOk
    apply first.trans (initiateValidatorExit (getValidator_setValidator_self set) ?_ exited)
    simp only [Bool.and_eq_true] at active
    exact activationLe_of_active active.1
  · cases ok; exact first

private theorem updateRegistryEntryElectra {epoch : Epoch} {index : Nat}
    (ok : Consensus.updateRegistryEntryElectra config epoch state index = .ok after) :
    Kept full delayed config state after := by
  simp only [Consensus.updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, ok⟩ := ok
  split at ok
  · rename_i queue
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
    exact setValidatorAt found set id id id (eligibleStep_queue _ queue.1)
  split at ok
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, converted, exited⟩ := ok
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    apply initiateValidatorExit
      (by simpa [getValidator_eq_getValidatorAt, indexEq] using found) ?_ exited
    simp only [Bool.and_eq_true] at active
    exact activationLe_of_active active.1
  split at ok
  · rename_i eligible
    have far := activationEpoch_of_isEligibleForActivation eligible
    apply setValidatorAt found (liftAccessor_ok.mp ok) _ id _ _ (reaches := fun gap held =>
      ⟨fun assigned => absurd (gap_far gap far) assigned,
        fun slashed => absurd far (held.2 slashed).2⟩)
      (keepsGapOrPassed := gapOrPassed_activate far rfl)
      (settles := fun held => held.imp (fun order => by
        change epoch ≤ v.exitEpoch
        rw [exit_pending order far]
        exact far_max _) id)
      (reachesOrPassed := fun held =>
        ⟨fun assigned => (held.1 assigned).imp (fun late => by
          -- An epoch past the largest one is the largest one.
          rw [far] at late
          exact UInt64.le_trans (far_max _) late) id,
        fun slashed => absurd far (held.2 slashed).2⟩)
    · intro h
      change epoch ≤ v.exitEpoch
      rw [exit_pending h (activationEpoch_of_isEligibleForActivation eligible)]
      exact far_max _
    · intro gap assigned
      exact absurd (gap_far gap (activationEpoch_of_isEligibleForActivation eligible)) assigned
    · intro _ _
      simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
      exact eligible.1
  · cases ok; exact refl _

private theorem foldActivateValidator :
    ∀ {indices : List ValidatorIndex} {state after : BeaconState preset fork},
      indices.Nodup →
      (∀ index ∈ indices, ∃ v, getValidator state index = .ok v ∧
        v.activationEpoch = FAR_FUTURE_EPOCH ∧
          v.activationEligibilityEpoch ≤ state.finalizedCheckpoint.epoch) →
      indices.foldlM activateValidator state = .ok after → Kept full delayed config state after
  | [], _, _, _, _, ok => by cases ok; exact refl _
  | index :: rest, state, after, unique, eligible, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    obtain ⟨v, found, far, low⟩ := eligible index List.mem_cons_self
    obtain ⟨absent, restUnique⟩ := List.nodup_cons.mp unique
    simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at first
    obtain ⟨old, read, _, _, set⟩ := first
    have equal := Except.ok.inj (read.symm.trans found)
    have farOld : old.activationEpoch = FAR_FUTURE_EPOCH := by rw [equal]; exact far
    have kept := setValidator (full := full) (delayed := delayed) (config := config) read set
      (fun h => by
      change _ ≤ old.exitEpoch
      rw [exit_pending h farOld]
      exact far_max _) id (fun gap assigned =>
        absurd (gap_far gap farOld) assigned) (fun _ _ => by subst equal; exact low)
      (reaches := fun gap held => ⟨fun assigned => absurd (gap_far gap farOld) assigned,
        fun slashed => absurd farOld (held.2 slashed).2⟩)
      (keepsGapOrPassed := gapOrPassed_activate farOld rfl)
      (settles := fun held => held.imp (fun order => by
        change _ ≤ old.exitEpoch
        rw [exit_pending order farOld]
        exact far_max _) id)
      (reachesOrPassed := fun held =>
        ⟨fun assigned => (held.1 assigned).imp (fun late => by
          -- An epoch past the largest one is the largest one.
          rw [farOld] at late
          exact UInt64.le_trans (far_max _) late) id,
        fun slashed => absurd farOld (held.2 slashed).2⟩)
    refine kept.trans (foldActivateValidator restUnique (fun other member => ?_) tail)
    have distinct : other ≠ index := fun same => absent (same ▸ member)
    obtain ⟨w, read, pending, lower⟩ := eligible other (List.mem_cons_of_mem _ member)
    exact ⟨w, (getValidator_setValidator_of_ne set distinct).trans read, pending,
      UInt64.le_trans lower kept.fin⟩

private theorem processRegistryUpdates
    (ok : Consensus.processRegistryUpdates config state = .ok after) :
    Kept full delayed config state after := by
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (Kept full delayed config state)
      (fun _ _ _ _ _ before ok => before.trans (updateRegistryEntryElectra ok)) (refl state) ok
  obtain ⟨updated, _, first, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
  have before : fork < .glamsterdam := Nat.lt_trans (Nat.lt_of_not_le electra) (by decide)
  have small : updated.validators.data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (updated.validators.size_le before) (UInt64.toNat_lt _)
  refine (foldlM (fun _ _ _ ok => updateRegistryEntry ok) first).trans
    (foldActivateValidator
      (List.Nodup.sublist (List.take_sublist _ _) (activationQueue_nodup small))
      (fun index member => ?_) activated)
  obtain ⟨position, v, equal, found, eligible⟩ :=
    mem_activationQueue (List.mem_of_mem_take member)
  refine ⟨v, ?_, activationEpoch_of_isEligibleForActivation eligible, ?_⟩
  swap
  · simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
    exact eligible.1
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have exact : index.toNat = position := by
    have bound : position < UInt64.size := by change position < 2 ^ 64; omega
    rw [← equal, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' bound]
  simp [getValidator, exact, found]

private theorem processPendingDeposits {electra : .pectra ≤ fork} (early : full → fork < .pq)
    (ok : Consensus.processPendingDeposits config checks state electra = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  exact (foldlM (fun _ _ _ => applyPendingDeposit early) run.applies).trans of_data

/-- A validator that is not yet activated, put back into the queue, stays not activated. -/
private theorem queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (waiting : ∀ v, getValidator state index = .ok v → v.activationEpoch = FAR_FUTURE_EPOCH)
    (ok : Consensus.queuePreActivation state electra index = .ok after) :
    Kept full delayed config state after := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, set₁, _, set₂, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  exact (of_data (state := state)).trans <|
    (setValidator (config := config) (old := v) (by exact found) set₂ id id id
      (fun _ assigned => absurd (waiting v found) assigned)).trans of_data

/-- Putting a validator back into the queue leaves the activation epoch of each validator. -/
private theorem queuePreActivation_activation {electra : .pectra ≤ fork}
    {index other : ValidatorIndex} {w : Validator}
    (ok : Consensus.queuePreActivation state electra index = .ok after)
    (found : getValidator after other = .ok w) :
    ∃ v, getValidator state other = .ok v ∧ v.activationEpoch = w.activationEpoch := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, readV, _, _, _, _, _, set₁, _, set₂, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  by_cases same : other = index
  · subst same
    have written := (getValidator_setValidator_self set₂).symm.trans found
    exact ⟨v, readV, by rw [← Except.ok.inj written]⟩
  · exact ⟨w, (getValidator_setValidator_of_ne set₂ same).symm.trans found, rfl⟩

private theorem foldQueuePreActivation {electra : .pectra ≤ fork} :
    ∀ {indices : List ValidatorIndex} {state after : BeaconState preset fork},
      (∀ index ∈ indices, ∀ v, getValidator state index = .ok v →
        v.activationEpoch = FAR_FUTURE_EPOCH) →
      indices.foldlM (fun s i => Consensus.queuePreActivation s electra i) state = .ok after →
      Kept full delayed config state after
  | [], _, _, _, ok => by cases ok; exact refl _
  | index :: rest, state, after, waiting, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    refine (queuePreActivation (config := config) (waiting index List.mem_cons_self) first).trans
      (foldQueuePreActivation (fun other member w found => ?_) tail)
    obtain ⟨v, read, same⟩ := queuePreActivation_activation first found
    exact same ▸ waiting other (List.mem_cons_of_mem _ member) v read

/-- The upgrade to PQ keeps the unassigned withdrawals of each validator.

A lowered exit at the largest epoch comes from an exit there, so the delay is zero if slashed. -/
private theorem migrated_unassigned {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {validator migrated : Validator} (holds : PqMigrated config pre index validator migrated)
    (unassigned : Unassigned config validator) : Unassigned config migrated := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have exitBound := validator.exitEpoch.toNat_lt
  have epochBound := (getCurrentEpoch pre).toNat_lt
  unfold PqMigrated at holds
  split at holds
  · -- A registered validator keeps its epochs and its flag.
    subst holds
    exact ⟨unassigned.1, unassigned.2⟩
  · obtain ⟨fits, rfl⟩ := holds
    -- The lowered exit is the largest epoch only when the old exit and the epoch are both.
    have lowered (largest : min validator.exitEpoch (getCurrentEpoch pre) = FAR_FUTURE_EPOCH) :
        validator.exitEpoch = FAR_FUTURE_EPOCH ∧
          (getCurrentEpoch pre).toNat = 2 ^ 64 - 1 := by
      have value := congrArg UInt64.toNat largest
      rw [UInt64.toNat_min, far] at value
      change validator.exitEpoch.toNat < 2 ^ 64 at exitBound
      change (getCurrentEpoch pre).toNat < 2 ^ 64 at epochBound
      exact ⟨UInt64.toNat_inj.mp (by rw [far]; omega), by omega⟩
    refine ⟨fun largest => ?_, fun slashed largest => unassigned.2 slashed (lowered largest).1⟩
    obtain ⟨exit, epoch⟩ := lowered largest
    have withdrawable := unassigned.1 exit
    change (if validator.slashed then validator.withdrawableEpoch else
      min validator.withdrawableEpoch
        (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)) = _
    cases slashed : validator.slashed
    · -- The sum of the epoch and the delay fits 64 bits, so the delay is zero.
      have sum := toNat_add_of_lt (fits (by simp [slashed]))
      have bound := fits (by simp [slashed])
      apply UInt64.toNat_inj.mp
      simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min, sum, withdrawable, far]
      omega
    · simpa only [↓reduceIte] using withdrawable

/-- With the delays ordered, the upgrade to PQ keeps the withdrawal delay of each validator.

An unregistered validator exits by the fork epoch.

Unless slashed, it withdraws by the unregistered delay after it, at least the least delay. -/
private theorem migrated_delayed {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {validator migrated : Validator} (holds : PqMigrated config pre index validator migrated)
    (ordered : config.WithdrawalDelaysOrdered) (delayed : Delayed config validator)
    (unassigned : Unassigned config validator) : Delayed config migrated := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have withdrawableBound := validator.withdrawableEpoch.toNat_lt
  have epochBound := (getCurrentEpoch pre).toNat_lt
  unfold Config.WithdrawalDelaysOrdered at ordered
  unfold PqMigrated at holds
  split at holds
  · subst holds
    intro assigned
    exact delayed assigned
  · obtain ⟨fits, rfl⟩ := holds
    intro _
    change (min validator.exitEpoch (getCurrentEpoch pre)).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      (if validator.slashed then validator.withdrawableEpoch else
        min validator.withdrawableEpoch
          (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)).toNat
    change validator.withdrawableEpoch.toNat < 2 ^ 64 at withdrawableBound
    change (getCurrentEpoch pre).toNat < 2 ^ 64 at epochBound
    by_cases exit : validator.exitEpoch = FAR_FUTURE_EPOCH
    · -- An unassigned exit has the largest withdrawable epoch.
      have withdrawable := congrArg UInt64.toNat (unassigned.1 exit)
      have exitNat := congrArg UInt64.toNat exit
      rw [far] at withdrawable exitNat
      cases slashed : validator.slashed
      · have bound := fits (by simp [slashed])
        have sum := toNat_add_of_lt bound
        simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min, sum]
        omega
      · -- A slashed validator with no assigned exit has a zero delay.
        have zero := unassigned.2 slashed exit
        simp only [↓reduceIte, UInt64.toNat_min]
        omega
    · have lower := delayed exit
      cases slashed : validator.slashed
      · have sum := toNat_add_of_lt (fits (by simp [slashed]))
        simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min, sum]
        omega
      · simp only [↓reduceIte, UInt64.toNat_min]
        omega

/-- An upgrade keeps the eligibility, the unassigned withdrawals and the finalized epoch.

The upgrade to PQ keeps the withdrawal delay when the delays are ordered.

It also needs the unassigned withdrawals before it.

The other upgrades keep the rest too. -/
private theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : Consensus.upgradeNext config checks pre = .ok post) (early : full → post.val.fork < .pq)
    (reaching : .pq ≤ post.val.fork → delayed) :
    Kept full delayed config pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact of_data (upgradeToAltair_spec upgraded).1
      (upgradeFrame_upgradeToAltair upgraded).finalized
      (upgradeFrame_upgradeToAltair upgraded).slot
  · subst ok; exact of_data
  · subst ok; exact of_data
  · subst ok; exact of_data
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, _, queued, compounded⟩ := upgraded
    have tail := foldlM (full := full) (delayed := delayed) (config := config) (fun _ _ _ ok => by
      rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
      · exact refl _
      · exact queueExcessActiveBalance queueOk) compounded
    have head := foldQueuePreActivation (full := full) (delayed := delayed) (config := config)
      (electra := by decide)
      (fun _ member _ found => by
        obtain ⟨w, read, far⟩ := preActivation_waiting
          (BeaconState.RegistryWithinLimit.indexable
            (by exact Serialization.Ssz.RootedForkList.size_le _ (by decide))) member
        simp only [getValidator, read, Except.ok.injEq] at found
        subst found
        exact far) queued
    exact (of_data (state := state)).trans (head.trans tail)
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact of_data (upgradeToFulu_spec upgraded).1 (upgradeFrame_upgradeToFulu upgraded).finalized
      (upgradeFrame_upgradeToFulu upgraded).slot
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact of_data (upgradeToGloas_spec upgraded).1 (upgradeFrame_upgradeToGloas upgraded).finalized
      (upgradeFrame_upgradeToGloas upgraded).slot
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact of_data (upgradeHezeFields_lists _).1
  · -- The upgrade to PQ keeps the activation, the eligibility and the finalized checkpoint.
    obtain ⟨upgradedState, upgraded, rfl⟩ := ok
    have late (f : full) : False := Nat.lt_irrefl _ (early f)
    have finalized := (upgradeFrame_upgradeToPq upgraded).finalized
    have size := upgradeToPq_validators_size upgraded
    -- Each validator after it migrates from the validator at its position before.
    have moved' {w : Validator} (member : w ∈ upgradedState.validators.data) :
        ∃ (position : Nat) (inside : position < state.validators.data.size),
          PqMigrated config state position.toUInt64 state.validators.data[position] w := by
      obtain ⟨position, inside, rfl⟩ := Array.mem_iff_getElem.mp member
      obtain ⟨migrated, found, moved⟩ :=
        upgradeToPq_validator upgraded (Array.getElem?_eq_getElem (size ▸ inside))
      have same := Option.some.inj (found.symm.trans (Array.getElem?_eq_getElem inside))
      exact ⟨position, size ▸ inside, same ▸ moved⟩
    have epoch : getCurrentEpoch upgradedState = getCurrentEpoch state := by
      simp only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot]
    -- A migrated validator keeps its activation and its flag, and its exit or one that has passed.
    have migrated {w : Validator} (member : w ∈ upgradedState.validators.data) :
        ∃ v ∈ state.validators.data, w.activationEpoch = v.activationEpoch ∧
          w.slashed = v.slashed ∧
            (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch ≤ getCurrentEpoch state) := by
      obtain ⟨position, inside, moved⟩ := moved' member
      refine ⟨_, Array.getElem_mem inside, ?_⟩
      unfold PqMigrated at moved
      split at moved
      · subst moved; exact ⟨rfl, rfl, .inl rfl⟩
      · obtain ⟨-, rfl⟩ := moved
        exact ⟨rfl, rfl, .inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_min]; omega))⟩
    refine ⟨fun f => (late f).elim, fun guard held w member => ?_, fun f => (late f).elim,
      by rw [finalized]; exact UInt64.le_refl _, fun held v member => ?_,
      fun f => (late f).elim, fun f => (late f).elim, fun held w member => ?_,
      fun held w member => ?_, fun held w member => ?_, fun held w member => ?_⟩
    rotate_right 3
    · obtain ⟨v, member, activation, -, exit⟩ := migrated member
      rw [epoch, activation]
      rcases exit with exit | passed
      · rw [exit]; exact held v member
      · exact .inr passed
    · obtain ⟨v, member, activation, slashed, exit⟩ := migrated member
      unfold ReachedOrPassed
      rw [epoch, activation, slashed]
      refine ⟨fun assigned => ?_, (held v member).2⟩
      rcases exit with exit | passed
      · rw [exit] at assigned ⊢; exact (held v member).1 assigned
      · exact .inr passed
    · obtain ⟨v, member, activation, -, exit⟩ := migrated member
      unfold GapOrPassed
      rw [epoch]
      rcases exit with exit | passed
      · rw [exit]
        exact Or.imp (fun gap => by simpa only [Gap, activation, exit] using gap) id
          (held v member)
      · exact .inr passed
    · obtain ⟨ordered, unassigned⟩ := guard (reaching (Nat.le_refl _))
      obtain ⟨position, inside, moved⟩ := moved' member
      exact migrated_delayed moved ordered (held _ (Array.getElem_mem inside))
        (unassigned _ (Array.getElem_mem inside))
    swap
    · obtain ⟨position, inside, moved⟩ := moved' member
      exact migrated_unassigned moved (held _ (Array.getElem_mem inside))
    obtain ⟨position, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    obtain ⟨migrated, found, moved⟩ :=
      upgradeToPq_validator upgraded (Array.getElem?_eq_getElem (size ▸ inside))
    have same := Option.some.inj (found.symm.trans (Array.getElem?_eq_getElem inside))
    have epochs : migrated.activationEpoch = state.validators.data[position].activationEpoch ∧
        migrated.activationEligibilityEpoch =
          state.validators.data[position].activationEligibilityEpoch := by
      unfold PqMigrated at moved
      split at moved
      · subst moved; exact ⟨rfl, rfl⟩
      · obtain ⟨-, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    rw [← same, epochs.1, epochs.2, finalized]
    exact held _ (Array.getElem_mem _)

private theorem processEffectiveBalanceUpdates
    (ok : Consensus.processEffectiveBalanceUpdates state = .ok after) :
    Kept full delayed config state after := by
  refine Consensus.processEffectiveBalanceUpdates_induction (Kept full delayed config state)
    (fun _ _ _ before ok => before.trans ?_) (refl state) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  exact setValidatorAt found set id id id (fun held => held)

/-- Only three epoch stages change the validators, and each of them keeps the order.

Justification is the one stage that can move the finalized epoch, so it is left out. -/
private theorem edge {stage : EpochStage} (early : full → fork < .pq)
    (later : stage ≠ .justification)
    (edge : EpochStage.Edge config checks stage state after) :
    Kept full delayed config state after := by
  have frame := EpochStage.Edge.frame edge later
  cases stage
  case registry => exact processRegistryUpdates edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits early edge
    · exact edge ▸ refl _
  case effectiveBalances => exact processEffectiveBalanceUpdates edge
  case justification => exact absurd rfl later
  all_goals
    exact of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)) frame.finalized
      frame.slot

/-- Justification keeps the validators.

From a valid state it does not lower the finalized epoch. -/
private theorem justification (valid : Invariant state)
    (ok : EpochStage.Edge config checks .justification state after) :
    Kept full delayed config state after := by
  obtain ⟨_, finalized, _, _, validators, _⟩ :=
    processJustificationAndFinalization_invariant valid.ordered valid.settled ok
  exact of_data_le (congrArg (·.data) validators) finalized
    (by simp only [getCurrentEpoch, processJustificationAndFinalization_slot ok]
        exact UInt64.le_refl _)

/-- An epoch keeps the order from a valid state: justification first, then the rest.

It keeps the eligibility and the unassigned withdrawals at every fork.

It keeps the withdrawal delay given the facts that the second guard asks for.

It keeps the rest under the first guard. -/
private theorem processEpoch (valid : Invariant state) (early : full → fork < .pq)
    (ok : Consensus.processEpoch config checks state = .ok after) :
    Kept full delayed config state after := by
  have trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.justification :: EpochStage.epochStages.tail) state after :=
    EpochTrace.run_ok_iff.mp ((processEpoch_eq_run config checks state).symm.trans ok)
  cases trace with
  | cons first rest =>
    have later : ∀ k ∈ EpochStage.epochStages.tail, k ≠ .justification := by
      intro k member
      cases k
      case justification =>
        simp [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
          EpochStage.tailStages] at member
      all_goals nofun
    refine (justification valid (EpochStage.action_cases.mp first)).trans ?_
    refine rest.transport (Kept full delayed config) refl (fun a b => a.trans b)
      fun k member _ _ computed => ?_
    exact edge early (later k member) (EpochStage.action_cases.mp computed)

private theorem advanceSlot (valid : Invariant state) (early : full → fork < .pq)
    (ok : Consensus.advanceSlot config checks state = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have frame := frame_processSlot run.cachedOk
  have first : Kept full delayed config state run.cached :=
    of_data (by rw [cachedEq]) frame.finalized frame.slot
  -- The epoch step keeps the invariant and the slot; the last step moves the slot on by one.
  obtain ⟨second, kept⟩ :
      Kept full delayed config run.cached run.epoched ∧ run.epoched.slot = state.slot := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨_, justifiedOk, later⟩ := processEpoch_frame epochedOk
      refine ⟨processEpoch (frame.invariant valid) early epochedOk, ?_⟩
      rw [later.toFrame.slot, processJustificationAndFinalization_slot justifiedOk, frame.slot]
    · rw [same]
      exact ⟨refl _, frame.slot⟩
  exact first.trans (second.trans (of_data_le (t := run.result) rfl
    (UInt64.le_refl _) (by
      rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact Nat.div_le_div_right (by rw [kept, run.next_toNat]; omega))))

private theorem processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : Consensus.processParentExecutionPayload config checks state gloas body = .ok after) :
    Kept full delayed config state after :=
  processParentExecutionPayload_step_of (Kept full delayed config) refl
    (fun one two => one.trans two)
    (fun frame same => of_data (congrArg (·.data) same) frame.finalized frame.slot)
    processWithdrawalRequest processConsolidationRequest processVoluntaryExitRequest ok

private theorem blockHeader {block : BeaconBlock preset fork}
    (ok : processBlockHeader state block = .ok after) : Kept full delayed config state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
  exact of_data

private theorem randao {body : BeaconBlockBody preset fork}
    (ok : processRandao config checks state body = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq ok
  exact of_data

private theorem eth1Data {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    (ok : processEth1Data before state body = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
  exact of_data (by rw [← rest]) (by rw [← rest]) (by rw [← rest])

/-- A block keeps the order, step by step of the block.

Each step that keeps the validators keeps the order, and so does each validator write. -/
private theorem processBlock {block : BeaconBlock preset fork}
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    Kept full delayed config state after := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have head : Kept full delayed config state run.input.result :=
    OperationsInput.step_of (Kept full delayed config) refl (fun one two => one.trans two)
      (fun _ paid => processParentExecutionPayload paid)
      blockHeader
      (fun _ executed => of_data (congrArg (·.data) (processBlockExecution_validators executed))
        (frame_processBlockExecution executed).finalized
        (frame_processBlockExecution executed).slot)
      randao (fun _ voted => eth1Data voted) (.of_run run.input)
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of (Kept full delayed config) refl (fun one two => one.trans two)
      processDeposit
      processVoluntaryExit processBlsToExecutionChange processExecutionRequests run.operatedOk
  have tail : Kept full delayed config run.operated run.result :=
    run.syncedStep_of (Kept full delayed config) refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact of_data
  exact head.trans <| (foldlM (fun _ _ _ ok => processProposerSlashing ok) proposersOk).trans <|
    (foldlM (fun _ _ _ ok => processAttesterSlashing ok) slashingsOk).trans <|
    (foldlM (fun _ _ _ ok => of_data (congrArg (·.data) (processAttestation_registry ok).1)
      (frame_processAttestation ok).finalized (frame_processAttestation ok).slot)
      attestedOk).trans <| rest.trans tail

end Kept

/-- All six properties that the walk carries. -/
private def Holds (config : Config) (s : BeaconState preset fork) : Prop :=
  ExitGap s ∧ ActivationExitOrder s ∧ ExitDelay config s ∧ Eligible s ∧ ExitUpper config s ∧
    Activated s

private theorem genesis {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    Holds config g.state := by
  obtain ⟨hash, time, deposits, _, ok⟩ := genesis
  obtain ⟨genesisTime, root, deposited, activated, finalRoot, depositedOk, activatedOk,
    equal⟩ := initializeBeaconStateFromEth1_ok ok
  have first := Kept.foldlM (full := True) (delayed := False) (config := config)
    (fun _ _ _ ok => Kept.genesisDeposit ok) depositedOk
  have second := Kept.foldlM (full := True) (delayed := False) (config := config)
    (fun _ _ _ ok => Kept.activateAtGenesis ok) activatedOk
  rw [equal]
  -- The empty state before the deposits has no validator.
  exact ⟨(first.trans second).3 trivial (by intro v member; simp [emptyGenesisState] at member),
    (first.trans second).1 trivial (by intro v member; simp [emptyGenesisState] at member),
    (first.trans second).2 nofun (by intro v member; simp [emptyGenesisState] at member),
    (first.trans second).eligible (by intro v member; simp [emptyGenesisState] at member),
    (first.trans second).upper trivial (by intro v member; simp [emptyGenesisState] at member),
    (first.trans second).activated trivial
      (by intro v member; simp [emptyGenesisState] at member)
      (by intro v member; simp [emptyGenesisState] at member)⟩

/-- The genesis state has no withdrawable epoch before an assigned exit. -/
private theorem genesis_unassigned {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    ExitUnassigned config g.state := by
  obtain ⟨hash, time, deposits, _, ok⟩ := genesis
  obtain ⟨genesisTime, root, deposited, activated, finalRoot, depositedOk, activatedOk,
    equal⟩ := initializeBeaconStateFromEth1_ok ok
  have first := Kept.foldlM (full := True) (delayed := False) (config := config)
    (fun _ _ _ ok => Kept.genesisDeposit ok) depositedOk
  have second := Kept.foldlM (full := True) (delayed := False) (config := config)
    (fun _ _ _ ok => Kept.activateAtGenesis ok) activatedOk
  rw [equal]
  -- The empty state before the deposits has no validator.
  exact (first.trans second).unassigned (by intro v member; simp [emptyGenesisState] at member)

/-- A chain step keeps the eligibility and the unassigned withdrawals at every fork.

It keeps the withdrawal delay when it ends before PQ.

It also does when the delays are ordered and the unassigned withdrawals hold before it.

It keeps the rest when it ends before PQ. -/
private theorem chainStep_kept {first last : ForkedBeaconState preset}
    (valid : Invariant first.state) (step : ChainStep config checks first last) :
    Kept (last.fork < .pq) (.pq ≤ last.fork) config first.state last.state := by
  have forward := step.fork_le
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have slot := Kept.advanceSlot (full := last.fork < .pq) (delayed := .pq ≤ last.fork) valid
      (fun early => Nat.lt_of_le_of_lt forward early) slotOk
    -- Each upgrade starts before the next one, so a guard on the last fork reaches back to it.
    exact processUpgrades_induction
      (property := fun post => (last.fork < .pq → post.fork < .pq) →
        (.pq ≤ post.fork → .pq ≤ last.fork) →
        Kept (last.fork < .pq) (.pq ≤ last.fork) config first.state post.state)
      (fun {_ post} before ok later reach =>
        (before (fun f => Nat.lt_trans post.property (later f))
          (fun l => reach (Nat.le_trans l (Nat.le_of_lt post.property)))).trans
          (Kept.upgradeNext ok later reach))
      (fun _ _ => slot) upgrades id id
  | block engine signed validate ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact Kept.processBlock run.processedOk

private theorem chainStep {first last : ForkedBeaconState preset}
    (valid : Invariant first.state) (holds : Holds config first.state)
    (step : ChainStep config checks first last) (early : last.fork < .pq) :
    Holds config last.state := by
  have kept := chainStep_kept valid step
  exact ⟨kept.3 early holds.1, kept.1 early holds.2.1,
    kept.2 (fun late => absurd late (Nat.not_le_of_lt early)) holds.2.2.1,
    kept.eligible holds.2.2.2.1, kept.upper early holds.2.2.2.2.1,
    kept.activated early holds.1 holds.2.2.2.2.2⟩

/-- Before PQ, every epoch stage keeps the order. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.activationExitOrder {k : EpochStage}
    {s t : BeaconState preset fork} (early : fork < .pq)
    (edge : EpochStage.Edge config checks k s t)
    (holds : ActivationExitOrder s) : ActivationExitOrder t := by
  by_cases justification : k = .justification
  · subst justification
    intro v member
    exact holds v ((congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)) ▸ member)
  · exact (Kept.edge (full := True) (delayed := False) (fun _ => early) justification edge).1
      trivial holds

/-- Every epoch stage keeps the order or the passed exit, at every fork. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.activationExitOrPassed {k : EpochStage}
    {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k s t)
    (holds : ActivationExitOrPassed s) : ActivationExitOrPassed t := by
  by_cases justification : k = .justification
  · subst justification
    intro v member
    rw [getCurrentEpoch, edge.slot_eq]
    exact holds v ((congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)) ▸ member)
  · exact (Kept.edge (full := False) (delayed := False) nofun justification edge).orPassed holds

/-- An epoch stage preserves the withdrawal delay of every assigned exit, at every fork. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.exit_withdrawable_delay {k : EpochStage}
    -- The epoch stage `k` takes `s` to `t`.
    {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k s t)
    -- At `s`, every validator with an assigned exit can withdraw only after the delay.
    (holds : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat) :
    -- At `t`, every validator with an assigned exit can withdraw only after the delay.
    ∀ (i : Nat) (v : Validator), t.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat := by
  have before : ExitDelay config s := by
    intro v member
    obtain ⟨i, inside, equal⟩ := Array.mem_iff_getElem.mp member
    exact holds i v (by simp [← equal, inside])
  intro i v found
  by_cases justification : k = .justification
  · subst justification
    exact before v ((congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)) ▸
      Array.mem_of_getElem? found)
  · exact (Kept.edge (full := False) (delayed := False) nofun justification edge).2 nofun before v
      (Array.mem_of_getElem? found)

theorem applyPendingDeposit {deposit : PendingDeposit} (early : fork < .pq)
    (holds : ActivationExitOrder state)
    (ok : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    ActivationExitOrder after :=
  (Kept.applyPendingDeposit (full := True) (delayed := False) (fun _ => early) ok).1 trivial holds

/-- From Gloas, the payload of the parent keeps the order. -/
theorem processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} (holds : ActivationExitOrder state)
    (ok : Consensus.processParentExecutionPayload config checks state gloas body = .ok after) :
    ActivationExitOrder after :=
  (Kept.processParentExecutionPayload (full := True) (delayed := False) ok).1 trivial holds

end ActivationExitOrder

/-- Every validator in a run from genesis to a state before PQ activates no later than it exits.

Each one with an assigned exit can withdraw only the withdrawal delay after that exit.

The upgrade to PQ breaks both: a validator without a PQ registration exits at the fork. -/
private theorem Run.activationExitDelay {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) (early : last.fork < .pq) :
    ActivationExitOrder.Holds config last.state := by
  have valid := Genesis.invariant genesis
  induction run with
  | nil => exact ActivationExitOrder.genesis genesis
  | snoc pre step ih =>
    -- The step starts no later than it ends, so before PQ.
    have before := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    exact ActivationExitOrder.chainStep (pre.invariant valid) (ih before) step.chainStep early

/-- Every validator in a run from genesis to a state before PQ activates no later than it exits.

The upgrade to PQ exits each validator without a PQ registration by the fork epoch.

That holds even for one not yet activated. -/
theorem Run.activationExitOrder {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) (early : last.fork < .pq) :
    ActivationExitOrder last.state :=
  (run.activationExitDelay genesis early).2.1

/-- From genesis to a state before PQ, an assigned exit follows the activation by a fixed gap.

The gap is one epoch and the seed lookahead.

The upgrade to PQ exits each validator without a PQ registration by the fork epoch.

One whose exit falls to the fork epoch loses the gap.

That is so if it activated fewer than `1 + MAX_SEED_LOOKAHEAD` epochs before that epoch.

That is also so if it has not activated. -/
theorem Run.exit_activation_gap {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) (early : last.fork < .pq) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ v.exitEpoch.toNat := by
  intro i v found
  exact (run.activationExitDelay genesis early).1 v (Array.mem_of_getElem? found)

/-- From genesis, each validator waits the withdrawal delay after its exit, at every fork.

It also has no withdrawable epoch before its exit is assigned.

A run that reaches PQ needs the two delays ordered. -/
private theorem Run.withdrawals {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (delays : .pq ≤ last.fork → config.WithdrawalDelaysOrdered) :
    ActivationExitOrder.ExitDelay config last.state ∧
      ActivationExitOrder.ExitUnassigned config last.state := by
  have valid := Genesis.invariant genesis
  induction run with
  | nil =>
    exact ⟨(ActivationExitOrder.genesis genesis).2.2.1,
      ActivationExitOrder.genesis_unassigned genesis⟩
  | snoc pre step ih =>
    -- The step starts no later than it ends, so the guard reaches back to its start.
    have held := ih fun late => delays (Nat.le_trans late step.chainStep.fork_le)
    have kept := ActivationExitOrder.chainStep_kept (pre.invariant valid) step.chainStep
    exact ⟨kept.delay (fun late => ⟨delays late, held.2⟩) held.1, kept.unassigned held.2⟩

/-- From genesis, each assigned exit waits the withdrawal delay, at every fork.

The upgrade to PQ lowers to the fork epoch the exit of an unregistered validator that exits later.

Unless it is slashed, it caps its withdrawable epoch.

The cap is the fork epoch plus `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`.

So a run that reaches PQ needs that delay to be at least `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

The mainnet and minimal configs order them. -/
theorem Run.exit_withdrawable_delay {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (delays : .pq ≤ last.fork → config.WithdrawalDelaysOrdered) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat := by
  intro i v found
  exact (run.withdrawals genesis delays).1 v (Array.mem_of_getElem? found)

/-- Before PQ, from genesis, a validator not slashed can withdraw exactly the delay after its exit.

Before its exit is assigned it has no withdrawable epoch either.

The upgrade to PQ makes an unregistered validator that is not slashed withdrawable.

It is withdrawable by the fork epoch plus `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`.

That differs from the delay after its lowered exit unless the two delays are equal. -/
theorem Run.withdrawable_eq_exit_delay {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) (early : last.fork < .pq) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = false →
      (v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  intro i v found unslashed
  have held := run.activationExitDelay genesis early
  have member := Array.mem_of_getElem? found
  by_cases exited : v.exitEpoch = FAR_FUTURE_EPOCH
  · exact .inl ⟨exited, (held.2.2.2.2.1 v member).1 exited⟩
  · have upper := (held.2.2.2.2.1 v member).2 unslashed exited
    have lower := held.2.2.1 v member exited
    exact .inr (by omega)

/-- From genesis, every validator exits no later than it can withdraw. -/
theorem Run.exitWithdrawableOrder {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ v ∈ last.state.validators.data, v.exitEpoch ≤ v.withdrawableEpoch :=
  -- Each valid block keeps this order, at every fork.
  (run.invariant (Genesis.invariant genesis)).exitsOrdered

/-- Before PQ, from genesis, a validator with an assigned exit has reached its activation.

The upgrade to PQ exits each validator without a PQ registration by the fork epoch.

That holds even for one not yet activated. -/
theorem Run.exit_activated {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) (early : last.fork < .pq) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch last.state := by
  intro i v found
  exact ((run.activationExitDelay genesis early).2.2.2.2.2 v (Array.mem_of_getElem? found)).1

/-- From genesis, at every fork, each validator activates no later than it exits, or has exited.

Each one with an exit still to come has reached its activation epoch. -/
private theorem Run.orPassed {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ActivationExitOrPassed last.state ∧ ActivationExitOrder.ActivatedOrPassed last.state := by
  have valid := Genesis.invariant genesis
  induction run with
  | nil =>
    -- The genesis state has the strict order and the activated validators.
    have held := ActivationExitOrder.genesis genesis
    exact ⟨fun v member => .inl (held.2.1 v member),
      fun v member => ⟨fun assigned => .inl ((held.2.2.2.2.2 v member).1 assigned),
        (held.2.2.2.2.2 v member).2⟩⟩
  | snoc pre step ih =>
    have kept := ActivationExitOrder.chainStep_kept (pre.invariant valid) step.chainStep
    exact ⟨kept.orPassed ih.1, kept.activatedOrPassed ih.2⟩

/-- From genesis, at every fork, each validator activates no later than it exits, or has exited.

At PQ a validator can exit before it activates, at the upgrade or by a legacy deposit.

That exit is the current epoch when it is set, and such a validator is never active. -/
theorem Run.activationExitOrPassed {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ActivationExitOrPassed last.state :=
  (run.orPassed genesis).1

/-- From genesis, at every fork, a validator with an assigned exit has reached its activation.

Otherwise its exit has passed. -/
theorem Run.exit_activated_or_passed {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch ≤ getCurrentEpoch last.state ∨
          v.exitEpoch ≤ getCurrentEpoch last.state := by
  intro i v found
  exact ((run.orPassed genesis).2 v (Array.mem_of_getElem? found)).1

private theorem Run.exitGapOrPassed {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ActivationExitOrder.ExitGapOrPassed last.state := by
  have valid := Genesis.invariant genesis
  induction run with
  | nil =>
    exact fun v member => .inl ((ActivationExitOrder.genesis genesis).1 v member)
  | snoc pre step ih =>
    exact (ActivationExitOrder.chainStep_kept (pre.invariant valid) step.chainStep).gapOrPassed ih

/-- From genesis, at every fork, an assigned exit keeps a gap after the activation, or has passed.

The gap is at least the seed lookahead and one epoch.

Before PQ the gap always holds; from PQ, an exit set by the upgrade or a legacy deposit can miss it.
-/
theorem Run.exit_activation_gap_or_passed {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ v.exitEpoch.toNat ∨
          v.exitEpoch ≤ getCurrentEpoch last.state := by
  intro i v found assigned
  exact (run.exitGapOrPassed genesis v (Array.mem_of_getElem? found)).imp (· assigned) id

/-- From genesis, at every fork, a slashed validator has an activation at or before the epoch.

The activation epoch is assigned. -/
theorem Run.slashed_activated {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = true →
      v.activationEpoch ≤ getCurrentEpoch last.state ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  intro i v found
  exact ((run.orPassed genesis).2 v (Array.mem_of_getElem? found)).2

/-- From genesis, at every fork, an assigned activation was eligible by the finalized epoch. -/
theorem Run.eligibility_le_finalized {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEligibilityEpoch ≤ last.state.finalizedCheckpoint.epoch := by
  suffices eligible : ActivationExitOrder.Eligible last.state from
    fun i v found => eligible v (Array.mem_of_getElem? found)
  have valid := Genesis.invariant genesis
  induction run with
  | nil => exact (ActivationExitOrder.genesis genesis).2.2.2.1
  | snoc pre step ih =>
    -- Each step keeps the eligibility, the upgrade to PQ too.
    exact (ActivationExitOrder.chainStep_kept (pre.invariant valid) step.chainStep).eligible ih

end EthLib.Consensus
