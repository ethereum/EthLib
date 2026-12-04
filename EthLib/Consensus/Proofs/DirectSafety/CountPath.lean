module

public import EthLib.Consensus.Proofs.DirectSafety.Cohorts
public import EthLib.Consensus.Proofs.DirectSafety.Safety
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The count path before Electra

The active validators of a branch before Electra follow a path that reads only its start.

The start is the active and scheduled validators of the first state of the branch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

namespace Apriori

/-- The active-count path before the fork: `A_0` is given, and `A_(t+1) = A_t + c A_t`.

Here `c` is the validator churn limit of Phase 0, a count of validators per epoch.

It is the active count over the churn quotient, and at least the minimum churn of Phase 0.

The path is a derived bound on the active count, not a rule of the specification. -/
def activeCountPath (config : Config) (start : Nat) : Nat → Nat
  | 0 => start
  | t + 1 => activeCountPath config start t + cohortCap config (activeCountPath config start t)

/-- `N`: the number of active keys at `x`. -/
noncomputable def referenceCount (x : ForkedBeaconState preset) : Nat :=
  (activeKeys x.state).card

/-- `Sx`: the number of validators whose activation epoch is set and after `x`. -/
def scheduledActivationCount (x : ForkedBeaconState preset) : Nat :=
  x.state.validators.data.toList.countP fun v =>
    decide (getCurrentEpoch x.state < v.activationEpoch) && v.activationEpoch != FAR_FUTURE_EPOCH

namespace Internal

open Uint64

/-- The count path grows with the number of epochs. -/
theorem countPath_monotone (config : Config) (start : Nat) :
    Monotone (activeCountPath config start) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- The active validators at `x` are at most its active keys, since registry keys are distinct. -/
theorem activeCount_le_refCount {g x : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (early : x.fork < .glamsterdam) : activeCount x.state ≤ referenceCount x := by
  have within := x.state.validators.bound early
  have inside : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      i.toNat < x.state.validators.data.size := fun i member => by
    obtain ⟨v, found, _⟩ := (mem_getActiveValidatorIndices within).mp member
    exact (Array.getElem?_eq_some_iff.mp found).1
  have nodup : (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).Nodup :=
    (getActiveValidatorIndices_sorted within _).imp fun {a b} less (same : a = b) => by
      subst same; exact UInt64.lt_irrefl _ less
  rw [activeCount, referenceCount, activeKeys, Finset.card_eq_sum_ones,
    keys_sum x.state _ (shared.pubkeysDistinct genesis) inside fun _ => 1,
    ← List.toFinset_card_of_nodup nodup, Finset.card_eq_sum_ones]
  exact (Finset.sum_congr rfl fun i member => by
    simp [Array.getElem?_eq_getElem (inside i (List.mem_toFinset.mp member))]).ge

/-- Before Electra, the validators given an activation epoch in the window follow `A_t`.

They are counted at the end `z` of a run from `x`, without those already exited at `x`.

`A_t` is the count path from the active and scheduled validators at `x`, after `t` epochs. -/
theorem windowActivations_le_countPath {g x z : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (tail : Run config checks x z) (early : z.fork < .pectra) :
    ((Finset.range z.state.validators.data.size).filter fun i =>
      (z.state.validators.data[i]?).any (·.activationEpoch != FAR_FUTURE_EPOCH) &&
        (x.state.validators.data[i]?).all fun w => w.activationEpoch == FAR_FUTURE_EPOCH ||
          decide (getCurrentEpoch x.state < w.exitEpoch)).card ≤
      activeCountPath config (referenceCount x + scheduledActivationCount x)
        ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) :=
  windowActivations_le tail early _ (Nat.add_le_add_right (activeCount_le_refCount shared genesis
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) (Nat.lt_trans early (by decide))))
    _) fun _ => Nat.le_refl _

/-- Before Electra, the active validators at each state of a branch from `x` follow `A_t`.

Each of them is given an activation epoch, and it had not exited at `x`.

So it is one of the validators given an activation epoch in the window.

Their count follows `A_t`. -/
theorem activeCount_le_countPath {g x z : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (tail : Run config checks x z) (early : z.fork < .pectra) :
    activeCount z.state ≤ activeCountPath config (referenceCount x + scheduledActivationCount x)
      ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) := by
  have within := z.state.validators.bound (Nat.lt_trans early (by decide))
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have life := tail.registryLifecycle
  refine Nat.le_trans ?_ (windowActivations_le_countPath shared genesis tail early)
  have nodup : (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).Nodup :=
    (getActiveValidatorIndices_sorted within _).imp fun {a b} less (same : a = b) => by
      subst same; exact UInt64.lt_irrefl _ less
  rw [activeCount, ← List.toFinset_card_of_nodup nodup,
    ← Finset.card_image_of_injective _ (fun a b same => UInt64.toNat_inj.mp same)]
  refine Finset.card_le_card fun i member => ?_
  obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨v, found, active⟩ := (mem_getActiveValidatorIndices within).mp
    (List.mem_toFinset.mp chosen)
  have activated := Consensus.Internal.assigned_of_active active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at active
  have exitBound := v.exitEpoch.toNat_lt
  simp only [Finset.mem_filter, Finset.mem_range, found, Option.any_some, bne_iff_ne, ne_eq,
    Bool.and_eq_true]
  refine ⟨(Array.getElem?_eq_some_iff.mp found).1, activated, ?_⟩
  -- A validator that had exited at `x` keeps its exit epoch, so it is not active at `z`.
  cases old : x.state.validators.data[j.toNat]? with
  | none => rfl
  | some w =>
    obtain ⟨v', found', kept⟩ := life.validators _ w old
    obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
    simp only [Option.all_some, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
    · right
      rw [UInt64.lt_iff_toNat_lt, assigned, far]
      omega
    · right
      have same := kept.exitEpoch assigned
      rw [UInt64.lt_iff_toNat_lt, ← same]
      omega

end Internal

end Apriori

end

end EthLib.Consensus.DirectSafety
