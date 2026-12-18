module

public import EthLib.Consensus.Proofs.Transition.Totality.Genesis
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Proposers
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Card
import EthLib.Base.Proofs.Nat
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.AssignedProposers
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.DepositCarryCore
import EthLib.Consensus.Proofs.Transition.ActiveKept
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Batteries.Data.UInt

/-!
# The facts that one step keeps for every validator

One induction over the steps of a run carries the facts about each validator that later proofs read.

They cover the cap of the effective balance, the assigned exits and the withdrawable epochs.

They also cover the balance that a validator holds before its activation.

The topic modules state them for a run, a block and an epoch.

The declarations here serve those modules only, in a namespace that is not a stable interface.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- At genesis, each validator's effective balance is at most the cap of its credentials. -/
theorem Genesis.effectiveBalance_capped {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    ∀ validator ∈ g.state.validators.data,
      validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset g.fork validator := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  exact (initializeBeaconStateFromEth1_withinBudget 0 (Nat.le_refl _) initialized).capped

namespace Internal

/-- Unassigned validators retain their effective-balance funding and eligibility threshold. -/
def UnassignedEligibleBalance {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.activationEpoch = FAR_FUTURE_EPOCH →
    (∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      (v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance) ∧ v.slashed = false

/-- From Electra, an eligible key that is not yet active keeps its activation reserve. -/
def ScheduledEligibleBalanceElectra {f : Fork} (s : BeaconState preset f) : Prop :=
  .pectra ≤ f → ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH) →
    getCurrentEpoch s < v.activationEpoch →
    ((getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
      ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧ v.slashed = false

/-- Before Electra, a scheduled key keeps its activation reserve until it becomes active. -/
def ScheduledEligibleBalance {f : Fork} (s : BeaconState preset f)
    (cutoff : Nat := (getCurrentEpoch s).toNat) : Prop :=
  f < .pectra → ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    cutoff < v.activationEpoch.toNat → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧
      ((getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
        ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      v.slashed = false

/-- A scheduled key keeps its activation reserve until it becomes active. -/
private def ScheduledFree {f : Fork} (s : BeaconState preset f)
    (cutoff : Nat := (getCurrentEpoch s).toNat) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    cutoff < v.activationEpoch.toNat → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧
      ((getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
        ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      v.slashed = false

private theorem ScheduledFree.restrict {f : Fork} {s : BeaconState preset f}
    {before after : Nat} (held : ScheduledFree s before) (later : before ≤ after) :
    ScheduledFree s after := by
  intro i v found future assigned
  exact held i v found (Nat.lt_of_le_of_lt later future) assigned

private theorem ScheduledFree.reframe {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {before after : Nat}
    (held : ScheduledFree s before) (later : before ≤ after)
    (forward : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    (validators : t.validators.data = s.validators.data)
    (balances : t.balances.data = s.balances.data) :
    ScheduledFree t after := by
  intro i v found future assigned
  obtain ⟨minimum, funding, unslashed⟩ := held
    i v (validators ▸ found) (Nat.lt_of_le_of_lt later future) assigned
  refine ⟨minimum, ?_, unslashed⟩
  intro distant
  obtain ⟨b, located, low⟩ := funding (by omega)
  exact ⟨b, by rw [balances]; exact located, low⟩

/-- A live candidate owns capped funding; assignment replaces it by a permanent MEB charge. -/
def preKeyCharge {f : Fork} (candidate : Nat → Bool)
    (s : BeaconState preset f) (i : Nat) : Nat :=
  if candidate i then
    ((s.validators.data[i]?).map fun v =>
      if v.activationEpoch = FAR_FUTURE_EPOCH then
        max v.effectiveBalance.toNat
          (min ((s.balances.data[i]?.map UInt64.toNat).getD 0)
            (maxEffectiveBalanceAtFork preset f v).toNat)
      else preset.MAX_EFFECTIVE_BALANCE.toNat).getD 0
  else 0

private theorem preKeyCharge_balance {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (credit : Nat → Nat)
    (growth : ∀ i, ((t.balances.data[i]?.map UInt64.toNat).getD 0) ≤
      ((s.balances.data[i]?.map UInt64.toNat).getD 0) + credit i) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i + credit i := by
  intro i
  have paid := growth i
  unfold preKeyCharge
  rw [same]
  split
  · cases found : s.validators.data[i]? with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      split <;> omega
  · omega

private theorem preKeyCharge_same {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (balances : t.balances = s.balances) :
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  intro i
  simp only [preKeyCharge, same, balances]

private theorem preKeyCharge_sum_range {f : Fork} (candidate : Nat → Bool)
    (s : BeaconState preset f) {size : Nat} (contains : s.validators.data.size ≤ size) :
    (∑ i ∈ Finset.range size, preKeyCharge candidate s i) =
      ∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i := by
  symm
  apply Finset.sum_subset (Finset.range_mono contains)
  intro i _ outside
  have absent : s.validators.data[i]? = none := Array.getElem?_eq_none (by
    simpa only [Finset.mem_range, not_lt] using outside)
  simp only [preKeyCharge, absent, Option.map_none, Option.getD_none, ite_self]

private theorem preKeyCharge_notRaised {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (lowered : ∀ i, BalanceNotRaised i s t) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i := by
  have growth := preKeyCharge_balance candidate same (fun _ => 0) (by
    intro i
    cases after : t.balances.data[i]? with
    | none => simp only [Option.map_none, Option.getD_none, Nat.zero_le]
    | some b =>
      obtain ⟨a, before, low⟩ := lowered i b after
      simpa only [after, before, Option.map_some, Option.getD_some, Nat.add_zero] using
        UInt64.le_iff_toNat_le.mp low)
  simpa only [Nat.add_zero] using growth

private theorem preKeyCharge_of_live_balances {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (matched : BalancesMatch s)
    (balances : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → ∀ balance,
      s.balances.data[i]? = some balance → t.balances.data[i]? = some balance) :
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  intro i
  cases found : s.validators.data[i]? with
  | none => simp only [preKeyCharge, same, found, Option.map_none, Option.getD_none]
  | some v =>
    by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
    · have inside : i < s.balances.data.size := by
        rw [matched]
        exact (Array.getElem?_eq_some_iff.mp found).1
      have read := Array.getElem?_eq_getElem inside
      simp only [preKeyCharge, same, found, pending, ↓reduceIte, Option.map_some,
        Option.getD_some, read, balances i v found pending _ read]
    · simp only [preKeyCharge, same, found, pending, ↓reduceIte, Option.map_some,
        Option.getD_some]

/-- At genesis, unassigned validators are funded and none is eligible yet. -/
private theorem genesis_unassigned_eligible_balance {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    UnassignedEligibleBalance g.state := by
  intro i v found pending
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  obtain ⟨funded, unassigned, unslashed⟩ := initializeBeaconStateFromEth1_unassigned_eligibility
    initialized i v found pending
  refine ⟨funded, ?_, unslashed⟩
  exact fun assigned => False.elim (assigned unassigned)

private theorem UnassignedEligibleBalance.transfer
    -- Two states, possibly at two different forks.
    {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- An unassigned validator funded in `s` stays funded in `t`.
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v → v.activationEpoch = FAR_FUTURE_EPOCH →
      s.balances.data[i]? = some b → v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
    -- The unassigned validators of `t` keep them too.
    UnassignedEligibleBalance t := by
  intro i v found pending
  have before := same ▸ found
  obtain ⟨⟨b, read, low⟩, eligible, unslashed⟩ := held i v before pending
  exact ⟨balances i v b before pending read low, eligible, unslashed⟩

private theorem UnassignedEligibleBalance.setBalance {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : UnassignedEligibleBalance s)
    (floor : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → v.effectiveBalance ≤ amount)
    (ok : s.setBalance index amount = .ok t) : UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setBalance_ok ok
  apply held.transfer (t := s.putBalance index.toNat inside amount) rfl
  intro i v b found pending read low
  by_cases same : index.toNat = i
  · subst i
    exact ⟨amount, by simp [BeaconState.putBalance], floor v found pending⟩
  · refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem UnassignedEligibleBalance.increase {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : UnassignedEligibleBalance s)
    (ok : increaseBalance s index amount = .ok t) : UnassignedEligibleBalance t := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (s.balances.data[index.toNat] + amount)) rfl
  intro i v b _ _ read low
  by_cases same : index.toNat = i
  · subst i
    have equal := Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans read)
    subst b
    refine ⟨s.balances.data[index.toNat] + amount, by simp [BeaconState.putBalance], ?_⟩
    apply UInt64.le_trans low
    apply UInt64.le_iff_toNat_le.mpr
    rw [Uint64.toNat_add_of_lt fits]
    omega
  · refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem UnassignedEligibleBalance.decrease {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : UnassignedEligibleBalance s)
    (assigned : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : decreaseBalance s index amount = .ok t) : UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (Uint64.saturatingSub s.balances.data[index.toNat] amount)) rfl
  intro i v b found pending read low
  have different : index.toNat ≠ i := by
    rintro rfl
    exact assigned v found pending
  refine ⟨b, ?_, low⟩
  simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, different] using read

private theorem UnassignedEligibleBalance.add {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (held : UnassignedEligibleBalance s) (matched : BalancesMatch s)
    (ok : addValidatorToRegistry s key credentials amount = .ok t) :
    UnassignedEligibleBalance t := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have sizes : s.validators.data.size = s.balances.data.size := matched.symm
  intro i v found pending
  rw [validators, Array.getElem?_push] at found
  split at found
  · rename_i equal
    cases found
    refine ⟨⟨amount, ?_, ?_⟩, fun impossible => (impossible rfl).elim, rfl⟩
    · simp [balances, equal, sizes]
    · apply UInt64.le_iff_toNat_le.mpr
      change (min (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT) _).toNat ≤ amount.toNat
      rw [UInt64.toNat_min]
      apply Nat.le_trans (Nat.min_le_left _ _)
      exact UInt64.le_iff_toNat_le.mp (UInt64.sub_le (Base.Uint64.mod_le _ _))
  · rename_i different
    obtain ⟨⟨b, read, low⟩, eligible, unslashed⟩ := held i v found pending
    exact ⟨⟨b, by simpa [balances, Array.getElem?_push, ← sizes, different] using read, low⟩,
      eligible, unslashed⟩

private theorem UnassignedEligibleBalance.setValidatorAt
    -- A state `s`, the state `t` after one write, and the validators before and after it.
    {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v w : Validator}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- Writing `w` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i w = .ok t)
    -- If `w` is unassigned, then `v` was unassigned too.
    (kept : w.activationEpoch = FAR_FUTURE_EPOCH →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧
      -- The effective balance of `w` is at most that of `v`.
      w.effectiveBalance ≤ v.effectiveBalance ∧
      -- If `w` has an eligibility epoch, its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
      (w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance) ∧
      -- And `w` is not slashed.
      w.slashed = false) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j old read pending
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at read
  split at read
  · rename_i equal
    subst j
    cases read
    obtain ⟨before, lower, eligible, unslashed⟩ := kept pending
    obtain ⟨⟨b, located, funded⟩, _, _⟩ :=
      held i v (getValidatorAt_eq_ok_iff.mp found) before
    exact ⟨⟨b, located, UInt64.le_trans lower funded⟩, eligible, unslashed⟩
  · exact held j old read pending

private theorem queueForActivation_eligibility
    -- A state, and a validator `v` before and `w` after the activation queue.
    {f : Fork} {s : BeaconState preset f}
    {v w : Validator}
    -- `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    -- If `v` has an eligibility epoch, its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
    (eligible : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance)
    -- The activation queue turns `v` into `w`.
    (ok : queueForActivation s v = .ok w) :
    -- The effective balance stays.
    w.effectiveBalance = v.effectiveBalance ∧
      -- The activation epoch stays.
      w.activationEpoch = v.activationEpoch ∧
      -- The slashed flag stays.
      w.slashed = v.slashed ∧
      -- If `w` has an eligibility epoch, its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
      (w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance) := by
  obtain ⟨_, rfl, -, kept⟩ := queueForActivation_ok ok
  refine ⟨rfl, rfl, rfl, fun assigned => ?_⟩
  cases queued : isEligibleForActivationQueue preset f v
  · exact eligible (kept queued ▸ assigned)
  · unfold isEligibleForActivationQueue at queued
    split at queued
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at queued
      exact UInt64.le_trans activation queued.2
    · simp only [Bool.and_eq_true, beq_iff_eq] at queued
      exact UInt64.le_of_eq queued.2.symm

/-- A whole minimum effective balance survives an update backed by that much balance. -/
private theorem updatedEffectiveBalance_minimum {cap balance effective result : Gwei}
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (old : preset.MAX_EFFECTIVE_BALANCE ≤ effective)
    (funded : preset.MAX_EFFECTIVE_BALANCE ≤ balance)
    (capped : preset.MAX_EFFECTIVE_BALANCE ≤ cap)
    (updated : updatedEffectiveBalance preset cap balance effective = .ok result) :
    preset.MAX_EFFECTIVE_BALANCE ≤ result := by
  rcases updatedEffectiveBalance_cases updated with rfl | rfl
  · exact old
  · apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_min, toNat_rounded]
    apply Nat.le_min.mpr
    constructor
    · have whole := congrArg UInt64.toNat aligned
      simp only [UInt64.toNat_mod, UInt64.toNat_zero] at whole
      simpa only [whole, Nat.sub_zero] using
        Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat
          (UInt64.le_iff_toNat_le.mp funded)
    · exact UInt64.le_iff_toNat_le.mp capped

private theorem ScheduledFree.transfer
    -- Two states, possibly at two different forks.
    {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    -- In `s`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree s)
    -- The current epoch of `t` is at or after that of `s`.
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- A key scheduled after the next epoch of `s` that is funded in `s` is still funded in `t`.
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v →
      (getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH → s.balances.data[i]? = some b →
      v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
    -- In `t`, each key scheduled after its current epoch keeps its activation reserve.
    ScheduledFree t := by
  intro i v found future assigned
  have before := same ▸ found
  have pending : (getCurrentEpoch s).toNat < v.activationEpoch.toNat :=
    Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp forward) future
  obtain ⟨minimum, funding, unslashed⟩ :=
    held i v before pending assigned
  refine ⟨minimum, ?_, unslashed⟩
  intro distant
  have pendingFar : (getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat := by
    have mono := UInt64.le_iff_toNat_le.mp forward
    omega
  obtain ⟨b, read, low⟩ := funding pendingFar
  exact balances i v b before pendingFar assigned read low

private theorem ScheduledFree.increase {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : ScheduledFree s)
    (ok : increaseBalance s index amount = .ok t) : ScheduledFree t := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (s.balances.data[index.toNat] + amount)) (UInt64.le_refl _) rfl
  intro i v b _ _ _ read low
  by_cases same : index.toNat = i
  · subst i
    have equal := Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans read)
    subst b
    refine ⟨s.balances.data[index.toNat] + amount, by simp [BeaconState.putBalance], ?_⟩
    apply UInt64.le_trans low
    apply UInt64.le_iff_toNat_le.mpr
    rw [Uint64.toNat_add_of_lt fits]
    omega
  · refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem ScheduledFree.decrease {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : ScheduledFree s)
    (active : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch ≤ getCurrentEpoch s)
    (ok : decreaseBalance s index amount = .ok t) : ScheduledFree t := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (Uint64.saturatingSub s.balances.data[index.toNat] amount))
    (UInt64.le_refl _) rfl
  intro i v b found future _ read low
  have different : index.toNat ≠ i := by
    rintro rfl
    have le := UInt64.le_iff_toNat_le.mp (active v found)
    omega
  refine ⟨b, ?_, low⟩
  simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, different] using read

private theorem ScheduledFree.setBalance {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : ScheduledFree s)
    (floor : ∀ v, s.validators.data[index.toNat]? = some v →
      getCurrentEpoch s < v.activationEpoch → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      v.effectiveBalance ≤ amount)
    (ok : s.setBalance index amount = .ok t) : ScheduledFree t := by
  obtain ⟨inside, rfl⟩ := setBalance_ok ok
  apply held.transfer (t := s.putBalance index.toNat inside amount) (UInt64.le_refl _) rfl
  intro i v b found distant assigned read low
  by_cases same : index.toNat = i
  · subst i
    exact ⟨amount, by simp [BeaconState.putBalance],
      floor v found (UInt64.lt_iff_toNat_lt.mpr (by omega)) assigned⟩
  · refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem ScheduledFree.effective
    -- A state `s`, the state `t` after one update, the validator `v`, its balance and the result.
    {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v : Validator} {balance result : Gwei}
    -- In `s`, each key scheduled after the next epoch keeps its activation reserve.
    (held : ScheduledFree s ((getCurrentEpoch s).toNat + 1))
    -- `MAX_EFFECTIVE_BALANCE` is a multiple of `EFFECTIVE_BALANCE_INCREMENT`.
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The cap of each validator of `s` is at least `MAX_EFFECTIVE_BALANCE`.
    (caps : ∀ v ∈ s.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset f v)
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- The balance at the position `i` of `s` is `balance`.
    (read : getBalanceAt s i = .ok balance)
    -- The update of the effective balance of `v`, under its cap, gives `result`.
    (scalar : updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset f v)
      balance v.effectiveBalance = .ok result)
    -- Writing `v` with the effective balance `result` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    -- In `t`, each key scheduled after the next epoch of `s` keeps its activation reserve.
    ScheduledFree t ((getCurrentEpoch s).toNat + 1) := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j w located future assigned
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at located
  split at located
  · rename_i equal
    subst j
    cases located
    obtain ⟨minimum, funding, unslashed⟩ :=
      held i v (getValidatorAt_eq_ok_iff.mp found) future assigned
    obtain ⟨b, owned, funded⟩ := funding future
    have equal := Option.some.inj (owned.symm.trans (getBalanceAt_eq_ok_iff.mp read))
    subst b
    refine ⟨updatedEffectiveBalance_minimum aligned minimum (UInt64.le_trans minimum funded)
      (caps v (mem_of_getValidatorAt found)) scalar, fun _ => ⟨balance, owned, ?_⟩, unslashed⟩
    rcases updatedEffectiveBalance_eq_or_le scalar with rfl | ⟨lower, _⟩
    · exact funded
    · exact lower
  · exact held j w located future assigned

private theorem ScheduledFree.setValidatorAt
    -- A state `s`, the state `t` after one write, and the validator `w` written.
    {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {w : Validator}
    -- In `s`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree s)
    -- Writing `w` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i w = .ok t)
    -- Assume `w` is scheduled after the current epoch.
    (kept : getCurrentEpoch s < w.activationEpoch →
      w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      -- Its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
      preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance ∧
        -- If it is scheduled after the next epoch, the balance at `i` in `s` covers it.
        ((getCurrentEpoch s).toNat + 1 < w.activationEpoch.toNat →
          ∃ b, s.balances.data[i]? = some b ∧ w.effectiveBalance ≤ b) ∧
        -- And `w` is not slashed.
        w.slashed = false) :
    -- In `t`, each key scheduled after the current epoch keeps its activation reserve.
    ScheduledFree t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j old read future assigned
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at read
  split at read
  · rename_i equal
    subst j
    cases read
    exact kept (UInt64.lt_iff_toNat_lt.mpr future) assigned
  · exact held j old read future assigned

private theorem ScheduledFree.setValidatorAt_kept {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v w : Validator}
    (held : ScheduledFree s) (found : getValidatorAt s i = .ok v)
    (set : s.setValidatorAt i w = .ok t)
    (epoch : w.activationEpoch = v.activationEpoch)
    (effective : w.effectiveBalance = v.effectiveBalance)
    (flag : w.slashed = v.slashed) : ScheduledFree t := by
  apply held.setValidatorAt set
  intro future assigned
  obtain ⟨minimum, funding, unslashed⟩ := held i v
    (getValidatorAt_eq_ok_iff.mp found)
    (by simpa only [epoch] using UInt64.lt_iff_toNat_lt.mp future) (epoch ▸ assigned)
  simpa only [epoch, effective, flag] using And.intro minimum (And.intro funding unslashed)

private theorem ScheduledFree.add {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (held : ScheduledFree s) (matched : BalancesMatch s)
    (ok : addValidatorToRegistry s key credentials amount = .ok t) :
    ScheduledFree t := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have slot : t.slot = s.slot := addValidatorToRegistry_slot ok
  intro i v found future assigned
  rw [validators, Array.getElem?_push] at found
  split at found
  · cases found
    exact (assigned rfl).elim
  · rename_i different
    have input := held i v found (by simpa only [getCurrentEpoch, slot] using future) assigned
    refine ⟨input.1, ?_, input.2.2⟩
    intro distant
    obtain ⟨b, located, low⟩ := input.2.1 (by simpa only [getCurrentEpoch, slot] using distant)
    refine ⟨b, ?_, low⟩
    rw [balances, Array.getElem?_push]
    split
    · rename_i equal
      have sizes : s.balances.data.size = s.validators.data.size := matched
      exact (different (equal.trans sizes)).elim
    · exact located

private theorem UnassignedEligibleBalance.effective
    -- A state `s`, the state `t` after one update, the validator `v`, its balance and the result.
    {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v : Validator} {balance result : Gwei}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- `MAX_EFFECTIVE_BALANCE` is a multiple of `EFFECTIVE_BALANCE_INCREMENT`.
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The cap of each validator of `s` is at least `MAX_EFFECTIVE_BALANCE`.
    (caps : ∀ v ∈ s.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset f v)
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- The balance at the position `i` of `s` is `balance`.
    (read : getBalanceAt s i = .ok balance)
    -- The update of the effective balance of `v`, under its cap, gives `result`.
    (scalar : updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset f v)
      balance v.effectiveBalance = .ok result)
    -- Writing `v` with the effective balance `result` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j w located pending
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at located
  split at located
  · rename_i equal
    subst j
    cases located
    obtain ⟨⟨b, owned, funded⟩, eligible, unslashed⟩ :=
      held i v (getValidatorAt_eq_ok_iff.mp found) pending
    have equal := Option.some.inj (owned.symm.trans (getBalanceAt_eq_ok_iff.mp read))
    subst b
    refine ⟨⟨balance, owned, ?_⟩, ?_, unslashed⟩
    · rcases updatedEffectiveBalance_eq_or_le scalar with rfl | ⟨lower, _⟩
      · exact funded
      · exact lower
    · intro queued
      have old := eligible queued
      exact updatedEffectiveBalance_minimum aligned old (UInt64.le_trans old funded)
        (caps v (mem_of_getValidatorAt found)) scalar
  · exact held j w located pending

private theorem UnassignedEligibleBalance.withdrawals
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Capella or later.
    {capella : .shapella ≤ f}
    -- The execution payload `payload` exists only when the fork is before Gloas.
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- The effective balance of each validator of `s` is at most its cap.
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v)
    -- Each unassigned validator of `s` becomes withdrawable after the current epoch.
    (unwithdrawable : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → getCurrentEpoch s < v.withdrawableEpoch)
    -- From Electra, no pending partial withdrawal names an unassigned validator.
    (unqueued : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → ∀ electra : .pectra ≤ f,
        ∀ pending ∈ (s.pendingPartialWithdrawals electra).data,
          pending.validatorIndex.toNat ≠ i)
    -- The withdrawal step takes `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  apply held.transfer same
  intro i v b found pending read low
  obtain ⟨later, located, retained⟩ := processWithdrawals_capped ok found
    (unwithdrawable i v found pending) (unqueued i v found pending) b read
  refine ⟨later, located, ?_⟩
  have bound := capped v (Array.mem_of_getElem? found)
  exact UInt64.le_trans (by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_min]
      exact Nat.le_min.mpr ⟨UInt64.le_iff_toNat_le.mp low, UInt64.le_iff_toNat_le.mp bound⟩)
    (UInt64.le_trans retained (by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_min]
      exact Nat.min_le_left _ _))

private theorem UnassignedEligibleBalance.ineligible {f : Fork} {s : BeaconState preset f}
    {i : Nat} {v : Validator} (held : UnassignedEligibleBalance s)
    (found : s.validators.data[i]? = some v) (pending : v.activationEpoch = FAR_FUTURE_EPOCH) :
    isEligibleValidator (getPreviousEpoch s) v = .ok false := by
  have unslashed := (held i v found pending).2.2
  have inactive : isActiveValidator v (getPreviousEpoch s) = false := by
    simp only [isActiveValidator, pending, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases later : FAR_FUTURE_EPOCH ≤ getPreviousEpoch s
    · apply Or.inr
      have bound := v.exitEpoch.toNat_lt
      have high := UInt64.le_iff_toNat_le.mp later
      intro less
      have low := UInt64.lt_iff_toNat_lt.mp less
      change 18446744073709551615 ≤ (getPreviousEpoch s).toNat at high
      omega
    · exact Or.inl later
  simp [isEligibleValidator, inactive, unslashed, pure, Except.pure]

private theorem rewardsAltair_ineligible_balance {f : Fork}
    {s t : BeaconState preset f} (altair : .altair ≤ f) (indexable : s.RegistryIndexable)
    (ok : processRewardsAndPenalties config s = .ok t) {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v)
    (ineligible : isEligibleValidator (getPreviousEpoch s) v = .ok false)
    (read : s.balances.data[i]? = some b) : t.balances.data[i]? = some b := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · obtain rfl := Except.ok.inj ((processRewardsAndPenalties_genesis config genesis).symm.trans ok)
    exact read
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have equal : s.validators.data[i] = v := (Array.getElem?_eq_some_iff.mp found).2
  obtain ⟨flags, inactivity, flagged, penalized, balances⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis ok
  have zero (delta) (member : delta ∈ flags ++ [inactivity]) :
      delta.1.getD i 0 = 0 ∧ delta.2.getD i 0 = 0 := by
    rcases List.mem_append.mp member with flag | last
    · obtain ⟨j, _, computed⟩ := mapM_ok_mem flagged _ flag
      obtain ⟨_, _, _, _, _, _, entries⟩ :=
        getFlagIndexDeltas_getD indexable computed
      obtain ⟨eligible, tested, empty, _⟩ := entries i inside
      rw [equal, ineligible, Except.ok.injEq] at tested
      exact empty tested.symm
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨_, _, entries⟩ := getInactivityPenaltyDeltas_getD_of_altair altair indexable
        penalized
      obtain ⟨eligible, tested, reward, penalty, _⟩ := entries i inside
      rw [equal, ineligible, Except.ok.injEq] at tested
      exact ⟨reward, penalty (.inl tested.symm)⟩
  have folded : (flags ++ [inactivity]).foldl (fun balance delta =>
      Uint64.saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) b = b := by
    have unchanged : ∀ (ds : List (Array Gwei × Array Gwei)),
        (∀ d ∈ ds, d.1.getD i 0 = 0 ∧ d.2.getD i 0 = 0) →
        ds.foldl (fun balance delta =>
          Uint64.saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) b = b := by
      intro ds
      induction ds with
      | nil => exact fun _ => rfl
      | cons d ds ih =>
        intro empty
        obtain ⟨reward, penalty⟩ := empty d List.mem_cons_self
        simp only [List.foldl_cons, reward, penalty, UInt64.add_zero]
        have unchanged : Uint64.saturatingSub b 0 = b := by
          simp [Uint64.saturatingSub]
          exact fun zero => zero.symm
        rw [unchanged]
        exact ih (fun d member => empty d (List.mem_cons_of_mem _ member))
    exact unchanged _ zero
  have value := (balances i).1 inside
  rw [read] at value
  change t.balances.data[i]? = some _ at value
  dsimp only at value
  rw [folded] at value
  exact value

private theorem UnassignedEligibleBalance.rewardsAltair_balance {f : Fork}
    {s t : BeaconState preset f} (altair : .altair ≤ f) (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v) (pending : v.activationEpoch = FAR_FUTURE_EPOCH)
    (read : s.balances.data[i]? = some b) : t.balances.data[i]? = some b :=
  rewardsAltair_ineligible_balance altair indexable ok found (held.ineligible found pending) read

private theorem ScheduledFree.ineligible {f : Fork} {s : BeaconState preset f}
    (held : ScheduledFree s)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    (future : getCurrentEpoch s < v.activationEpoch)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    isEligibleValidator (getPreviousEpoch s) v = .ok false := by
  have unslashed := (held i v found (UInt64.lt_iff_toNat_lt.mp future) assigned).2.2
  have inactive : isActiveValidator v (getPreviousEpoch s) = false := by
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    exact UInt64.not_le.mpr
      (UInt64.lt_of_le_of_lt (getPreviousEpoch_le s) future)
  simp [isEligibleValidator, inactive, unslashed, pure, Except.pure]

private theorem ScheduledFree.rewardsAltair {f : Fork}
    {s t : BeaconState preset f} (altair : .altair ≤ f) (indexable : s.RegistryIndexable)
    (held : ScheduledFree s)
    (ok : processRewardsAndPenalties config s = .ok t) : ScheduledFree t := by
  have same : t.validators.data = s.validators.data := by
    rw [processRewardsAndPenalties_frame ok]
  have slot : t.slot = s.slot := by rw [processRewardsAndPenalties_frame ok]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl])
    same _
  intro i v b found future assigned read low
  exact ⟨b, rewardsAltair_ineligible_balance altair indexable ok found
    (held.ineligible found (UInt64.lt_iff_toNat_lt.mpr (by omega)) assigned) read, low⟩

private theorem UnassignedEligibleBalance.rewardsAltair {f : Fork}
    {s t : BeaconState preset f} (altair : .altair ≤ f) (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) : UnassignedEligibleBalance t := by
  apply held.transfer (by rw [processRewardsAndPenalties_frame ok])
  intro i v b found pending read low
  exact ⟨b, held.rewardsAltair_balance altair indexable ok found pending read, low⟩

private theorem preKeyCharge_rewardsAltair {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (altair : .altair ≤ f) (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) :
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  have registry : t.validators.data = s.validators.data := by
    rw [processRewardsAndPenalties_frame ok]
  intro i
  cases found : s.validators.data[i]? with
  | none => simp only [preKeyCharge, registry, found, Option.map_none, Option.getD_none]
  | some v =>
    by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
    · obtain ⟨⟨b, read, _⟩, _⟩ := held i v found pending
      have same := held.rewardsAltair_balance altair indexable ok found pending read
      simp only [preKeyCharge, registry, found, read, same]
    · simp only [preKeyCharge, registry, found, Option.map_some, pending, ↓reduceIte]

private theorem preKeyCharge_slashings {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (ok : processSlashings s = .ok t) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i :=
  preKeyCharge_notRaised candidate (by rw [processSlashings_frame ok])
    (balanceNotRaised_processSlashings ok)

private theorem rewardsPhase0_ineligible_balance {f : Fork}
    {s t : BeaconState preset f} (before : f < .altair)
    (ok : processRewardsAndPenalties config s = .ok t) {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v)
    (ineligible : isEligibleValidator (getPreviousEpoch s) v = .ok false)
    (read : s.balances.data[i]? = some b) :
    ∃ c, t.balances.data[i]? = some c ∧ b ≤ c := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · obtain rfl := Except.ok.inj ((processRewardsAndPenalties_genesis config genesis).symm.trans ok)
    exact ⟨b, read, UInt64.le_refl _⟩
  have early : f < .glamsterdam := Nat.lt_trans before (by decide)
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have equal : s.validators.data[i] = v := (Array.getElem?_eq_some_iff.mp found).2
  obtain ⟨rewards, penalties, deltas, balances⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair before genesis ok
  obtain ⟨source, target, head, inclusion, inactivity, sourced, targeted, headed,
    included, penalized, entries⟩ := getAttestationDeltas_getD before deltas
  have component {attestations : Array (PendingAttestation preset)}
      {deltas : Array Gwei × Array Gwei}
      (computed : getAttestationComponentDeltas s attestations = .ok deltas) :
      deltas.2.getD i 0 = 0 := by
    obtain ⟨_, _, _, _, _, _, entries⟩ :=
      getAttestationComponentDeltas_getD
        (BeaconState.RegistryWithinLimit.indexable (s.validators.size_le early)) computed
    obtain ⟨eligible, tested, empty, _⟩ := entries i inside
    rw [equal, ineligible, Except.ok.injEq] at tested
    exact (empty tested.symm).2
  have sourceZero : source.2.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp sourced
    exact component computed
  have targetZero : target.2.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp targeted
    exact component computed
  have headZero : head.2.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp headed
    exact component computed
  have inactivityZero : inactivity.2.getD i 0 = 0 := by
    obtain ⟨_, leak, _, quiet, leaking⟩ := getInactivityPenaltyDeltas_getD_of_lt_altair
      before (BeaconState.RegistryWithinLimit.indexable (s.validators.size_le early)) penalized
    cases leak with
    | false => exact quiet rfl i
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, entries⟩ := leaking rfl
      obtain ⟨eligible, tested, empty, _⟩ := entries i inside
      rw [equal, ineligible, Except.ok.injEq] at tested
      exact empty tested.symm
  have penaltyZero : penalties.getD i 0 = 0 := by
    apply UInt64.toNat_inj.mp
    simpa [sourceZero, targetZero, headZero, inactivityZero] using (entries i inside).2
  obtain ⟨old, located, fits, value⟩ := (balances i).1 inside
  obtain rfl := Option.some.inj (read.symm.trans located)
  refine ⟨b + rewards.getD i 0, ?_, ?_⟩
  · have zero (amount : Gwei) : Uint64.saturatingSub amount 0 = amount := by
      simp [Uint64.saturatingSub]
      exact fun equal => equal.symm
    simpa only [penaltyZero, zero] using value
  · apply UInt64.le_iff_toNat_le.mpr
    rw [Uint64.toNat_add_of_lt fits]
    omega

private theorem UnassignedEligibleBalance.rewards {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) : UnassignedEligibleBalance t := by
  by_cases altair : .altair ≤ f
  · exact held.rewardsAltair altair indexable ok
  apply held.transfer (by rw [processRewardsAndPenalties_frame ok])
  intro i v b found pending read low
  obtain ⟨c, located, raised⟩ := rewardsPhase0_ineligible_balance (Nat.lt_of_not_le altair)
    ok found (held.ineligible found pending) read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem ScheduledFree.rewards {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (held : ScheduledFree s)
    (ok : processRewardsAndPenalties config s = .ok t) : ScheduledFree t := by
  by_cases altair : .altair ≤ f
  · exact held.rewardsAltair altair indexable ok
  have same : t.validators.data = s.validators.data := by
    rw [processRewardsAndPenalties_frame ok]
  have slot : t.slot = s.slot := by rw [processRewardsAndPenalties_frame ok]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl])
    same _
  intro i v b found future assigned read low
  obtain ⟨c, located, raised⟩ := rewardsPhase0_ineligible_balance (Nat.lt_of_not_le altair)
    ok found (held.ineligible found (UInt64.lt_iff_toNat_lt.mpr (by omega)) assigned) read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem slashings_unslashed_balance {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (ok : processSlashings s = .ok t) {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v) (unslashed : v.slashed = false)
    (read : s.balances.data[i]? = some b) : t.balances.data[i]? = some b := by
  have notDue : ¬ SlashingPenaltyDue preset (getCurrentEpoch s) v := by
    intro due
    simp [SlashingPenaltyDue, unslashed] at due
  by_cases electra : .pectra ≤ f
  · obtain ⟨_, _, _, _, balances⟩ := processSlashings_balances_of_electra electra
      indexable ok
    obtain ⟨w, located, value⟩ := (balances i).1 (Array.getElem?_eq_some_iff.mp found).1
    obtain rfl := Option.some.inj (found.symm.trans located)
    simpa [read, notDue] using value
  · obtain ⟨_, _, _, _, balances⟩ := processSlashings_balances_of_lt_electra
      (Nat.lt_of_not_le electra) ok
    obtain ⟨w, located, value⟩ := (balances i).1 (Array.getElem?_eq_some_iff.mp found).1
    obtain rfl := Option.some.inj (found.symm.trans located)
    simpa [read, notDue] using value

private theorem UnassignedEligibleBalance.slashings {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s) (ok : processSlashings s = .ok t) :
    UnassignedEligibleBalance t := by
  apply held.transfer (by rw [processSlashings_frame ok])
  intro i v b found pending read low
  exact ⟨b, slashings_unslashed_balance indexable ok found (held i v found pending).2.2 read, low⟩

private theorem ScheduledFree.slashings {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (held : ScheduledFree s) (ok : processSlashings s = .ok t) :
    ScheduledFree t := by
  have same : t.validators.data = s.validators.data := by rw [processSlashings_frame ok]
  have slot : t.slot = s.slot := by rw [processSlashings_frame ok]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl]) same _
  intro i v b found future assigned read low
  exact ⟨b, slashings_unslashed_balance indexable ok found
    (held i v found (by omega) assigned).2.2 read, low⟩

private theorem attestation_balance_not_lowered {f : Fork}
    {s t : BeaconState preset f} {parentSlot : Slot} {attestation : Attestation preset f}
    (ok : processAttestation config checks s parentSlot attestation = .ok t)
    (i : Nat) (b : Gwei) (read : s.balances.data[i]? = some b) :
    ∃ c, t.balances.data[i]? = some c ∧ b ≤ c := by
  by_cases altair : .altair ≤ f
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, balances⟩ :=
      processAttestationAltair_balance ok
    obtain ⟨now, located, value⟩ := balances i b read
    refine ⟨now, located, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [value]
    exact Nat.le_add_right _ _
  · obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept := recordPendingAttestation_ok recorded
    split at kept <;>
    · obtain ⟨_, rest⟩ := kept
      exact ⟨b, by rw [show _ = s.balances from congrArg (·.balances) rest]; exact read,
        UInt64.le_refl _⟩

private theorem UnassignedEligibleBalance.attestation {f : Fork}
    {s t : BeaconState preset f} {parentSlot : Slot} {attestation : Attestation preset f}
    (held : UnassignedEligibleBalance s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    UnassignedEligibleBalance t := by
  apply held.transfer (congrArg (·.data) (processAttestation_registry ok).1)
  intro i v b _ _ read low
  obtain ⟨c, located, raised⟩ := attestation_balance_not_lowered ok i b read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem ScheduledFree.attestation {f : Fork}
    {s t : BeaconState preset f} {parentSlot : Slot} {attestation : Attestation preset f}
    (held : ScheduledFree s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    ScheduledFree t := by
  have slot := (frame_processAttestation ok).slot
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl])
    (congrArg (·.data) (processAttestation_registry ok).1)
  intro i v b _ _ _ read low
  obtain ⟨c, located, raised⟩ := attestation_balance_not_lowered ok i b read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem sync_member_not_unassigned
    -- The state `s` is of the fork `f`.
    {f : Fork} {s : BeaconState preset f}
    -- The fork `f` is Altair or later, and `members` is an array of validator indices.
    {altair : .altair ≤ f} {members : Array ValidatorIndex}
    -- The keys of the current sync committee map to the indices `members` in the registry.
    (mapped : (s.currentSyncCommittee altair).value.pubkeys.toArray.mapM
      (validatorIndexOfPubkey s) = .ok members)
    -- The position `i` of the registry holds `v`.
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    -- No key of the current sync committee is the key of `v`.
    (excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      key ≠ v.pubkey)
    -- The index `member` is among `members`.
    {member : ValidatorIndex} (named : member ∈ members.toList) :
    -- That index is not `i`.
    member.toNat ≠ i := by
  intro same
  have onList : (s.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
      (validatorIndexOfPubkey s) = .ok members.toList := by
    rw [← Array.toList_mapM, mapped]
    rfl
  obtain ⟨key, keyed, image⟩ := mapM_ok_mem onList member named
  unfold validatorIndexOfPubkey at image
  split at image
  · rename_i position located
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at image
    obtain ⟨there, equal⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    rw [(Uint64.ofNatChecked_ok_iff.mp image).2] at same
    subst i
    rw [Array.getElem?_eq_getElem there, Option.some.injEq] at found
    subst v
    exact excluded key (by simpa using keyed) (beq_iff_eq.mp equal.1).symm
  · cases image

private theorem sync_excluded_balance_not_lowered
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f} {aggregate : SyncAggregate preset}
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t)
    {i : Nat} {v : Validator} {b : Gwei}
    -- The position `i` of the registry holds `v`.
    (found : s.validators.data[i]? = some v)
    -- No key of the current sync committee is the key of `v`.
    (excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ≠ v.pubkey)
    -- The balance of `i` in `s` is `b`.
    (read : s.balances.data[i]? = some b) :
    -- The balance of `i` in `t` is at least `b`.
    ∃ c, t.balances.data[i]? = some c ∧ b ≤ c := by
  obtain ⟨reward, proposerReward, members, chosen, _, _, mapped, _, balances⟩ :=
    processSyncAggregate_balance ok
  obtain ⟨final, located, value⟩ := balances i b read
  have apart : ∀ member ∈ (members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      member.1.toNat ≠ i := by
    intro member inside
    exact sync_member_not_unassigned mapped found excluded
      (List.of_mem_zip (by simpa only [Array.toList_zip] using inside)).1
  refine ⟨final, located, UInt64.le_iff_toNat_le.mpr ?_⟩
  rw [value]
  apply List.foldlRecOn (motive := fun n : Nat => b.toNat ≤ n)
    (members.zip aggregate.syncCommitteeBits.bits.toArray).toList _ (Nat.le_refl _)
  intro balance previous member inside
  by_cases signed : member.2 = true
  · simp only [signed, ↓reduceIte]
    omega
  · simpa [signed, apart member inside] using previous

private theorem UnassignedEligibleBalance.sync
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f} {aggregate : SyncAggregate preset}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- No key of the current sync committee is the key of an unassigned validator.
    (excluded : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH →
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ≠ v.pubkey)
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  apply held.transfer (by rw [shape])
  intro i v b found pending read low
  obtain ⟨c, located, raised⟩ :=
    sync_excluded_balance_not_lowered ok found (excluded i v found pending) read
  exact ⟨c, located, UInt64.le_trans low raised⟩

/-- Ordered preset caps and retained compounding credentials make a validator's cap monotone. -/
private theorem maxEffectiveBalanceAtFork_mono {f h : Fork} {v w : Validator}
    (caps : CapOrder preset)
    (forks : f ≤ h)
    (credentials : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true) :
    maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset h w := by
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
  split <;> rename_i before
  · have later : Fork.pectra ≤ h := Nat.le_trans before forks
    rw [ite_eq_left later]
    split <;> rename_i compound
    · rw [ite_eq_left (credentials compound)]
      exact UInt64.le_refl _
    · split
      · exact caps.compounding
      · exact UInt64.le_refl _
  · split
    · split
      · exact UInt64.le_trans caps.activation caps.compounding
      · exact caps.activation
    · exact UInt64.le_refl _

private theorem capped_setValidatorAt
    -- Two states, a position `i` and a validator `v`.
    {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator}
    -- The effective balance of each validator of `s` is at most its cap.
    (capped : ∀ w ∈ s.validators.data,
      w.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f w)
    -- The effective balance of `v` is at most its cap.
    (bound : v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v)
    -- Writing `v` at the position `i` takes `s` to `t`.
    (ok : s.setValidatorAt i v = .ok t) :
    -- The effective balance of each validator of `t` is at most its cap.
    ∀ w ∈ t.validators.data,
      w.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f w := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
  intro w member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact capped w old
  · exact bound

/-- Each end of a queued consolidation has assigned activation at its stable index. -/
def AssignedTargets {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingConsolidations electra).data.toList,
    ∀ index ∈ [entry.sourceIndex, entry.targetIndex],
      ∃ v, s.validators.data[index.toNat]? = some v ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH

/-- The ends of the queued consolidations are assigned, and reached when `reached` holds. -/
private def TargetsAt {f : Fork} (reached : Prop) (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingConsolidations electra).data.toList,
    ∀ index ∈ [entry.sourceIndex, entry.targetIndex],
      ∃ v, s.validators.data[index.toNat]? = some v ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
          (reached → v.activationEpoch ≤ getCurrentEpoch s)

private theorem TargetsAt.old {f : Fork} {s : BeaconState preset f} {reached : Prop}
    (held : TargetsAt reached s) : AssignedTargets s := by
  intro electra entry member index named
  obtain ⟨v, found, assigned, _⟩ := held electra entry member index named
  exact ⟨v, found, assigned⟩

private theorem AssignedTargets.at {f : Fork} {s : BeaconState preset f}
    (held : AssignedTargets s) : TargetsAt False s := by
  intro electra entry member index named
  obtain ⟨v, found, assigned⟩ := held electra entry member index named
  exact ⟨v, found, assigned, fun impossible => impossible.elim⟩

private theorem TargetsAt.transfer {f : Fork} {s t : BeaconState preset f} {reached : Prop}
    (held : TargetsAt reached s) (life : RegistryLifecycle s t)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (subset : ∀ electra : .pectra ≤ f,
      ∀ entry ∈ (t.pendingConsolidations electra).data.toList,
        entry ∈ (s.pendingConsolidations electra).data.toList) : TargetsAt reached t := by
  intro electra entry member index named
  obtain ⟨v, found, assigned, active⟩ := held electra entry (subset electra entry member) index
    named
  obtain ⟨w, read, kept⟩ := life.validators index.toNat v found
  refine ⟨w, read, (kept.activationEpoch assigned) ▸ assigned, fun reach => ?_⟩
  have reached := active reach
  rw [← kept.activationEpoch assigned] at reached
  exact UInt64.le_trans reached forward

private theorem UnassignedEligibleBalance.consolidations {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f}
    (held : UnassignedEligibleBalance s) (sources : AssignedTargets s)
    (ok : processPendingConsolidations s electra = .ok t) :
    UnassignedEligibleBalance t := by
  apply held.transfer (congrArg (·.data) (processPendingConsolidations_kept ok).1)
  intro i v b found pending read low
  have excluded (entry : PendingConsolidation)
      (member : entry ∈ (s.pendingConsolidations electra).data) :
      entry.sourceIndex.toNat ≠ i := by
    intro same
    obtain ⟨w, located, assigned⟩ := sources electra entry (by simpa using member)
      entry.sourceIndex (by simp)
    rw [same, found, Option.some.injEq] at located
    subst w
    exact assigned pending
  obtain ⟨now, located, rose⟩ := processPendingConsolidations_balanceNotLowered ok excluded b read
  exact ⟨now, located, UInt64.le_trans low rose⟩

private theorem ScheduledFree.consolidations {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f}
    (held : ScheduledFree s) (sources : TargetsAt True s)
    (ok : processPendingConsolidations s electra = .ok t) :
    ScheduledFree t := by
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, (frame_processPendingConsolidations ok).slot, UInt64.le_refl])
    (congrArg (·.data) (processPendingConsolidations_kept ok).1)
  intro i v b found distant _ read low
  have excluded (entry : PendingConsolidation)
      (member : entry ∈ (s.pendingConsolidations electra).data) :
      entry.sourceIndex.toNat ≠ i := by
    intro same
    obtain ⟨w, located, _, active⟩ := sources electra entry (by simpa using member)
      entry.sourceIndex (by simp)
    rw [same, found, Option.some.injEq] at located
    subst w
    exact UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr (by omega)) (active trivial)
  obtain ⟨now, located, rose⟩ := processPendingConsolidations_balanceNotLowered ok excluded b read
  exact ⟨now, located, UInt64.le_trans low rose⟩

private theorem property_of_key_provenance
    -- A state, a property of validators and a list of keys.
    {f : Fork} {s : BeaconState preset f}
    (P : Validator → Prop)
    -- No two validators of `s` share a key.
    {keys : List Cryptography.Bls.BLSPubkey} (unique : PubkeysDistinct s)
    -- Each key of the list is the key of some validator of `s` with the property.
    (assigned : ∀ key ∈ keys,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        P v) :
    -- Each validator of `s` whose key is in the list has the property.
    ∀ key ∈ keys, ∀ (i : Nat) (v : Validator),
      s.validators.data[i]? = some v → v.pubkey = key →
      P v := by
  intro key member i v found equal
  obtain ⟨j, w, read, keyed, active⟩ := assigned key member
  obtain rfl := unique.index_eq found read (equal.trans keyed.symm)
  obtain rfl := Option.some.inj (found.symm.trans read)
  exact active

private theorem UnassignedEligibleBalance.sync_of_provenance
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f} {aggregate : SyncAggregate preset}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- No two validators of `s` share a key.
    (unique : PubkeysDistinct s)
    -- Each key of the current sync committee is the key of a validator with an activation epoch.
    (assigned : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  apply held.sync (ok := ok)
  intro i v found pending key member equal
  exact property_of_key_provenance (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    unique assigned key member i v found equal.symm pending

private theorem ScheduledFree.sync
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f} {aggregate : SyncAggregate preset}
    -- In `s`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree s)
    -- No two validators of `s` share a key.
    (unique : PubkeysDistinct s)
    -- Each key of the current sync committee is the key of a validator with an activation epoch.
    (bounded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        -- That activation epoch is at most the next epoch.
        v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1)
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- In `t`, each key scheduled after the current epoch keeps its activation reserve.
    ScheduledFree t := by
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  have slot : t.slot = s.slot := by rw [shape]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl]) (by rw [shape])
  intro i v b found distant _ read low
  have excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      key ≠ v.pubkey := by
    intro key member equal
    have bound := property_of_key_provenance
      (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1)
      unique bounded key member i v found equal.symm
    omega
  obtain ⟨c, located, raised⟩ := sync_excluded_balance_not_lowered ok found excluded read
  exact ⟨c, located, UInt64.le_trans low raised⟩

def AssignedPartials {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingPartialWithdrawals electra).data.toList,
    ∃ v, s.validators.data[entry.validatorIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH

/-- The queued partial withdrawals are assigned, and reached when `reached` holds. -/
private def PartialsAt {f : Fork} (reached : Prop) (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingPartialWithdrawals electra).data.toList,
    ∃ v, s.validators.data[entry.validatorIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (reached → v.activationEpoch ≤ getCurrentEpoch s)

private theorem PartialsAt.old {f : Fork} {s : BeaconState preset f} {reached : Prop}
    (held : PartialsAt reached s) : AssignedPartials s := by
  intro electra entry member
  obtain ⟨v, found, assigned, _⟩ := held electra entry member
  exact ⟨v, found, assigned⟩

private theorem AssignedPartials.at {f : Fork} {s : BeaconState preset f}
    (held : AssignedPartials s) : PartialsAt False s := by
  intro electra entry member
  obtain ⟨v, found, assigned⟩ := held electra entry member
  exact ⟨v, found, assigned, fun impossible => impossible.elim⟩

private theorem PartialsAt.transfer {f : Fork} {s t : BeaconState preset f} {reached : Prop}
    (held : PartialsAt reached s) (life : RegistryLifecycle s t)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (subset : ∀ electra : .pectra ≤ f,
      ∀ entry ∈ (t.pendingPartialWithdrawals electra).data.toList,
        entry ∈ (s.pendingPartialWithdrawals electra).data.toList) : PartialsAt reached t := by
  intro electra entry member
  obtain ⟨v, found, assigned, active⟩ := held electra entry (subset electra entry member)
  obtain ⟨w, read, kept⟩ := life.validators entry.validatorIndex.toNat v found
  refine ⟨w, read, (kept.activationEpoch assigned) ▸ assigned, fun reach => ?_⟩
  have reached := active reach
  rw [← kept.activationEpoch assigned] at reached
  exact UInt64.le_trans reached forward

private theorem PartialsAt.drop {f : Fork} {s : BeaconState preset f} {reached : Prop}
    (held : PartialsAt reached s) (electra : .pectra ≤ f) (count : UInt64) :
    PartialsAt reached (updatePendingPartialWithdrawals s electra count) := by
  intro witness entry member
  apply held witness entry
  simp only [updatePendingPartialWithdrawals, Array.toList_extract,
    List.extract_eq_take_drop] at member
  exact List.mem_of_mem_drop (List.mem_of_mem_take member)

private theorem PartialsAt.increase {f : Fork} {s t : BeaconState preset f} {reached : Prop}
    {index amount : UInt64} (held : PartialsAt reached s)
    (ok : increaseBalance s index amount = .ok t) : PartialsAt reached t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  exact held

private theorem PartialsAt.decrease {f : Fork} {s t : BeaconState preset f} {reached : Prop}
    {index amount : UInt64} (held : PartialsAt reached s)
    (ok : decreaseBalance s index amount = .ok t) : PartialsAt reached t := by
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  exact held

private theorem PartialsAt.attestation {f : Fork} {reached : Prop}
    {s t : BeaconState preset f} {parentSlot : Slot} {attestation : Attestation preset f}
    (held : PartialsAt reached s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    PartialsAt reached t := by
  by_cases altair : .altair ≤ f
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have flags (participation : EpochParticipation preset f) :
        PartialsAt reached (setEpochParticipation s
          (attestation.data.target.epoch == getCurrentEpoch s) participation) := by
      rw [setEpochParticipation_eq]
      exact held
    have paid := (flags _).increase run.raisedOk
    rw [run.result_writes]
    exact paid
  · intro electra
    exact (altair (Nat.le_trans (by decide : Fork.altair ≤ .pectra) electra)).elim

private theorem AssignedPartials.excludes {f : Fork} {s : BeaconState preset f}
    (held : AssignedPartials s) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) (electra : .pectra ≤ f)
    (entry : PendingPartialWithdrawal)
    (member : entry ∈ (s.pendingPartialWithdrawals electra).data) :
    entry.validatorIndex.toNat ≠ i := by
  intro same
  obtain ⟨w, read, assigned⟩ := held electra entry
    (List.mem_toArray.mp (by simpa using member))
  rw [same, found, Option.some.injEq] at read
  subst w
  exact assigned pending

private theorem PartialsAt.excludes_scheduled {f : Fork} {s : BeaconState preset f}
    (held : PartialsAt True s) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v)
    (future : getCurrentEpoch s < v.activationEpoch) (electra : .pectra ≤ f)
    (entry : PendingPartialWithdrawal)
    (member : entry ∈ (s.pendingPartialWithdrawals electra).data) :
    entry.validatorIndex.toNat ≠ i := by
  intro same
  obtain ⟨w, read, _, active⟩ := held electra entry
    (List.mem_toArray.mp (by simpa using member))
  rw [same, found, Option.some.injEq] at read
  subst w
  exact UInt64.not_le.mpr future (active trivial)

private theorem PartialsAt.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {reached : Prop} {i : Nat} {v w : Validator} (held : PartialsAt reached s)
    (found : getValidatorAt s i = .ok v) (set : s.setValidatorAt i w = .ok t)
    (kept : v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) :
    PartialsAt reached t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro electra entry member
  obtain ⟨old, read, assigned, active⟩ := held electra entry member
  by_cases equal : entry.validatorIndex.toNat = i
  · have same := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans (equal ▸ read))
    subst old
    refine ⟨w, by simp [BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, equal], ?_, ?_⟩
    · rw [kept assigned]; exact assigned
    · intro reach; rw [kept assigned]; exact active reach
  · exact ⟨old, by simpa [BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, Ne.symm equal] using read,
      assigned, active⟩

private theorem PartialsAt.setValidator {f : Fork} {s t : BeaconState preset f}
    {reached : Prop} {i : ValidatorIndex} {v w : Validator} (held : PartialsAt reached s)
    (found : getValidator s i = .ok v) (set : s.setValidator i w = .ok t)
    (kept : v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) :
    PartialsAt reached t :=
  held.setValidatorAt (by simpa only [getValidator_eq_getValidatorAt] using found)
    (by simpa only [setValidator_eq_setValidatorAt] using set) kept

private theorem unassigned_withdrawable_far {f : Fork} {s : BeaconState preset f}
    (activation : ActivationExitOrder s) (exits : ExitsOrdered s)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) :
    v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
  have member := Array.mem_of_getElem? found
  have low := UInt64.le_iff_toNat_le.mp
    (UInt64.le_trans (activation v member) (exits v member))
  rw [pending] at low
  apply UInt64.toNat_inj.mp
  have bound := v.withdrawableEpoch.toNat_lt
  change 18446744073709551615 ≤ v.withdrawableEpoch.toNat at low
  change v.withdrawableEpoch.toNat = 18446744073709551615
  omega

private theorem UnassignedEligibleBalance.withdrawals_of_provenance
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Capella or later.
    {capella : .shapella ≤ f}
    -- The execution payload `payload` exists only when the fork is before Gloas.
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- Each validator of `s` activates at or before its exit epoch.
    (activation : ActivationExitOrder s)
    -- Each validator of `s` exits at or before its withdrawable epoch.
    (exits : ExitsOrdered s)
    -- From Electra, each pending partial withdrawal names a validator with an activation epoch.
    (partials : AssignedPartials s)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- The current epoch of `s` is below `FAR_FUTURE_EPOCH`.
    (before : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    -- The effective balance of each validator of `s` is at most its cap.
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v)
    -- The withdrawal step takes `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  apply held.withdrawals same capped
    (fun i v found pending => by
      rw [unassigned_withdrawable_far activation exits found pending]
      exact before)
    (fun _ _ found pending electra entry member =>
      partials.excludes found pending electra entry member) ok

private theorem ScheduledFree.withdrawals
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Capella or later.
    {capella : .shapella ≤ f}
    -- The execution payload `payload` exists only when the fork is before Gloas.
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- In `s`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree s)
    -- Each validator of `s` activates at or before its exit epoch.
    (activation : ActivationExitOrder s)
    -- Each validator of `s` exits at or before its withdrawable epoch.
    (exits : ExitsOrdered s)
    -- From Electra, each pending partial withdrawal names a validator activated by now.
    (partials : PartialsAt True s)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- The effective balance of each validator of `s` is at most its cap.
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v)
    -- The withdrawal step takes `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) :
    -- In `t`, each key scheduled after the current epoch keeps its activation reserve.
    ScheduledFree t := by
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, (frame_processWithdrawals ok).slot, UInt64.le_refl])
    same
  intro i v b found distant _ read low
  have member := Array.mem_of_getElem? found
  have unwithdrawable : getCurrentEpoch s < v.withdrawableEpoch := by
    exact UInt64.lt_of_lt_of_le
      (show getCurrentEpoch s < v.activationEpoch from UInt64.lt_iff_toNat_lt.mpr (by omega))
      (UInt64.le_trans (activation v member) (exits v member))
  obtain ⟨later, located, retained⟩ := processWithdrawals_capped ok found unwithdrawable
    (fun electra entry member => partials.excludes_scheduled found
      (UInt64.lt_iff_toNat_lt.mpr (by omega)) electra entry member) b read
  refine ⟨later, located, ?_⟩
  exact UInt64.le_trans (by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_min]
      exact Nat.le_min.mpr ⟨UInt64.le_iff_toNat_le.mp low,
        UInt64.le_iff_toNat_le.mp (capped v member)⟩)
    (UInt64.le_trans retained (by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_min]
      exact Nat.min_le_left _ _))

private theorem assigned_and_reached_of_active {v : Validator} {epoch : Epoch} {reached : Prop}
    (active : isActiveValidator v epoch = true) :
    v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (reached → v.activationEpoch ≤ epoch) :=
  ⟨assigned_of_active active, fun _ => activationLe_of_active active⟩

private theorem assigned_and_le_of_active {v : Validator} {epoch : Epoch}
    (active : isActiveValidator v epoch = true) :
    v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ epoch :=
  ⟨assigned_of_active active, activationLe_of_active active⟩

structure CapStep (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  capped : (∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v) →
    ∀ v ∈ t.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset h v
  monotone : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset h w
  forward : getCurrentEpoch s ≤ getCurrentEpoch t
  forks : f ≤ h
  proposers : AssignedProposers s → AssignedProposers t
  targets : AssignedTargets s → AssignedTargets t
  retired : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≤ getCurrentEpoch s →
    v.slashed = false → v.withdrawableEpoch ≤ getCurrentEpoch s →
    w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch
  withdrawal : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w →
    (v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch) ∧
    (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        (getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat)
  appended : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    ∀ j w, s.validators.data.size ≤ j → t.validators.data[j]? = some w →
      w.slashed = true → w.exitEpoch ≠ FAR_FUTURE_EPOCH
  frozen : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    w.exitEpoch = v.exitEpoch ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true)

theorem CapStep.refl {f : Fork} (s : BeaconState preset f) : CapStep config s s := by
  refine ⟨id, fun _ v found => ⟨v, found, UInt64.le_refl _⟩, UInt64.le_refl _,
    Nat.le_refl _, id, id, ?_, ?_, ?_, ?_⟩
  · intro i v w before after _ flag _
    obtain rfl := Option.some.inj (before.symm.trans after)
    exact ⟨flag, rfl, rfl⟩
  · intro i v w before after
    have eq := Option.some.inj (before.symm.trans after)
    subst w
    exact ⟨fun slashed assigned => ⟨slashed, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩
  · intro _ j w outside found _
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    omega
  · intro i v w before after _
    obtain rfl := Option.some.inj (before.symm.trans after)
    exact ⟨rfl, id⟩

theorem CapStep.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : CapStep config s t) (two : CapStep config t u) : CapStep config s u where
  capped := two.capped ∘ one.capped
  monotone i v found := by
    obtain ⟨w, read, first⟩ := one.monotone i v found
    obtain ⟨z, read', second⟩ := two.monotone i w read
    exact ⟨z, read', UInt64.le_trans first second⟩
  forward := UInt64.le_trans one.forward two.forward
  forks := Nat.le_trans one.forks two.forks
  proposers := two.proposers ∘ one.proposers
  targets := two.targets ∘ one.targets
  retired i v z before after assigned flag withdrawn := by
    obtain ⟨w, middle, _⟩ := one.monotone i v before
    obtain ⟨flag', exit, withdrawal⟩ := one.retired i v w before middle assigned flag withdrawn
    obtain ⟨flag'', exit', withdrawal'⟩ := two.retired i w z middle after
      (exit ▸ UInt64.le_trans assigned one.forward) flag'
      (withdrawal ▸ UInt64.le_trans withdrawn one.forward)
    exact ⟨flag'', exit'.trans exit, withdrawal'.trans withdrawal⟩
  withdrawal i v z before after := by
    obtain ⟨w, middle, _⟩ := one.monotone i v before
    obtain ⟨kept, newly⟩ := one.withdrawal i v w before middle
    obtain ⟨kept', newly'⟩ := two.withdrawal i w z middle after
    constructor
    · intro slashed assigned
      obtain ⟨flag, assigned', bound⟩ := kept slashed assigned
      obtain ⟨flag', assigned'', bound'⟩ := kept' flag assigned'
      exact ⟨flag', assigned'', bound'.trans bound⟩
    · intro delay unslashed slashed
      cases flag : w.slashed with
      | false =>
        obtain ⟨assigned, bound⟩ := newly' delay flag slashed
        have forward := UInt64.le_iff_toNat_le.mp one.forward
        exact ⟨assigned, by omega⟩
      | true =>
        obtain ⟨assigned, bound⟩ := newly delay unslashed flag
        obtain ⟨_, assigned', bound'⟩ := kept' flag assigned
        exact ⟨assigned', by rw [bound']; exact bound⟩
  appended delay j z outside after slashed := by
    by_cases inside : j < t.validators.data.size
    · have middle : t.validators.data[j]? = some t.validators.data[j] :=
        Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
      generalize t.validators.data[j] = w at middle
      cases flag : w.slashed with
      | false => exact ((two.withdrawal j w z middle after).2 delay flag slashed).1
      | true =>
        exact ((two.withdrawal j w z middle after).1 flag
          (one.appended delay j w outside middle flag)).2.1
    · exact two.appended delay j z (by omega) after slashed
  frozen i v z before after assigned := by
    obtain ⟨w, middle, _⟩ := one.monotone i v before
    obtain ⟨exit, credentials⟩ := one.frozen i v w before middle assigned
    obtain ⟨exit', credentials'⟩ := two.frozen i w z middle after (exit ▸ assigned)
    exact ⟨exit'.trans exit, credentials ∘ credentials'⟩

theorem CapStep.data
    -- Two states of one fork.
    {f : Fork} {s t : BeaconState preset f}
    -- The registry stays, by default by definition.
    (same : t.validators.data = s.validators.data := by rfl)
    -- The slot stays.
    (slot : t.slot = s.slot := by rfl)
    -- The proposer lookahead stays.
    (cache : t.proposerLookahead = s.proposerLookahead := by rfl)
    -- The queued consolidations keep ends with an assigned activation epoch.
    (targets : AssignedTargets s → AssignedTargets t := by
      intro held electra entry member index named
      exact ⟨_, (held electra entry member index named).choose_spec.1,
        (held electra entry member index named).choose_spec.2⟩) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t := by
  constructor
  · simpa only [same] using (id : (∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v) → _)
  · intro i v found
    exact ⟨v, same ▸ found, UInt64.le_refl _⟩
  · rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  · exact Nat.le_refl _
  · exact fun held => held.transfer (.of_data same) fun late => ⟨late, congrFun cache late⟩
  · exact targets
  · intro i v w before after _ flag _
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨flag, rfl, rfl⟩
  · intro i v w before after
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨fun slashed assigned => ⟨slashed, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩
  · intro _ j w outside found _
    rw [same] at found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    omega
  · intro i v w before after _
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨rfl, id⟩

private structure CapStepR (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop extends CapStep config s t where
  targetsAt : ∀ c, TargetsAt c s → TargetsAt c t
  targets := fun held => (targetsAt False held.at).old

private theorem CapStepR.refl {f : Fork} (s : BeaconState preset f) : CapStepR config s s :=
  { CapStep.refl s with targetsAt := fun _ => id }

private theorem CapStepR.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : CapStepR config s t) (two : CapStepR config t u) : CapStepR config s u :=
  { one.toCapStep.trans two.toCapStep with
    targetsAt := fun c =>
      two.targetsAt c ∘ one.targetsAt c }

private theorem CapStepR.data
    -- Two states of one fork.
    {f : Fork} {s t : BeaconState preset f}
    -- The registry stays, by default by definition.
    (same : t.validators.data = s.validators.data := by rfl)
    -- The slot stays.
    (slot : t.slot = s.slot := by rfl)
    -- The proposer lookahead stays.
    (cache : t.proposerLookahead = s.proposerLookahead := by rfl)
    -- If the epoch does not go back, the queued consolidations keep assigned and reached ends.
    (targets : getCurrentEpoch s ≤ getCurrentEpoch t →
      ∀ c, TargetsAt c s → TargetsAt c t := by
      intro forward c held electra entry member index named
      obtain ⟨v, found, assigned, active⟩ := held electra entry member index named
      exact ⟨v, found, assigned, fun reach => UInt64.le_trans (active reach) forward⟩) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t :=
  have forward : getCurrentEpoch s ≤ getCurrentEpoch t := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  { CapStep.data same slot cache (fun held => (targets forward False held.at).old) with
    targetsAt := targets forward }

private theorem CapStep.setValidatorAt
    -- A state `s`, the state `t` after one write, and the validators `v` before and `w` after it.
    {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v w : Validator}
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- The cap of `w` is at least the cap of `v`.
    (monotone : maxEffectiveBalanceAtFork preset f v ≤
      maxEffectiveBalanceAtFork preset f w)
    -- If the effective balance of `v` is at most its cap, so is that of `w`.
    (bound : v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v →
      w.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f w)
    -- Writing `w` at the position `i` takes `s` to `t`.
    (ok : s.setValidatorAt i w = .ok t)
    -- If `v` is slashed with an assigned exit epoch, so is `w`, with the same withdrawable epoch.
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    -- With a positive withdrawal delay, a newly slashed `w` has an assigned exit epoch.
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        -- Its withdrawable epoch is at least `EPOCHS_PER_SLASHINGS_VECTOR` after the current one.
        (getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    -- An assigned activation epoch of `v` stays.
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _; rfl)
    -- An unslashed `v` that has exited and is withdrawable keeps its flag and both epochs.
    (retired : v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    -- An assigned exit stays, and `w` has compounding credentials only if `v` had them.
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch = v.exitEpoch ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨rfl, id⟩) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t := by
  refine {
    capped := ?_
    monotone := ?_
    forward := ?_
    forks := ?_
    proposers := ?_
    targetsAt := ?targetsAt
    retired := ?_
    withdrawal := ?_
    appended := ?_
    frozen := ?_ }
  · intro capped
    exact capped_setValidatorAt capped (bound (capped v (mem_of_getValidatorAt found))) ok
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    have read := getValidatorAt_eq_ok_iff.mp found
    intro j old located
    by_cases eq : j = i
    · subst j
      rw [read, Option.some.injEq] at located
      subst old
      exact ⟨w, by simp [BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set], monotone⟩
    · refine ⟨old, ?_, UInt64.le_refl _⟩
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Ne.symm eq] using located
  · obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
    exact UInt64.le_refl _
  · exact Nat.le_refl _
  · intro held fulu j member
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    obtain ⟨old, read, active⟩ := held fulu j member
    by_cases eq : j.toNat = i
    · have same := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans
        (eq ▸ read))
      subst old
      refine ⟨w, ?_, (assigned active) ▸ active⟩
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, eq]
    · refine ⟨old, ?_, active⟩
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm eq] using read
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    intro j old final before after assigned flag withdrawn
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at after
    split at after
    · rename_i eq
      subst j
      obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans before)
      cases after
      exact retired assigned flag withdrawn
    · obtain rfl := Option.some.inj (before.symm.trans after)
      exact ⟨flag, rfl, rfl⟩
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    intro j old final before after
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at after
    split at after
    · rename_i eq
      subst j
      have eq := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans before)
      subst old
      cases after
      exact ⟨kept, newly⟩
    · have eq := Option.some.inj (before.symm.trans after)
      subst final
      exact ⟨fun flag assigned => ⟨flag, assigned, rfl⟩,
        fun _ unslashed slashed => by simp [unslashed] at slashed⟩

  · intro _ j final outside after _
    obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
    have inside := (Array.getElem?_eq_some_iff.mp after).1
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.size_set] at inside
    omega
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    intro j old final before after assigned
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at after
    split at after
    · rename_i eq
      subst j
      obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans before)
      cases after
      exact frozen assigned
    · obtain rfl := Option.some.inj (before.symm.trans after)
      exact ⟨rfl, id⟩
  case targetsAt =>
    intro c held electra entry member index named
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    obtain ⟨old, read, active, reached⟩ := held electra entry member index named
    by_cases eq : index.toNat = i
    · have same := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans
        (eq ▸ read))
      subst old
      refine ⟨w, ?_, (assigned active) ▸ active, fun reach => (assigned active) ▸ reached reach⟩
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, eq]
    · refine ⟨old, ?_, active, reached⟩
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm eq] using read

private theorem CapStep.setValidator
    -- A state `s`, the state `t` after one write, and the validators `v` before and `w` after it.
    {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v w : Validator}
    -- The index `i` of `s` holds `v`.
    (found : getValidator s i = .ok v)
    -- The cap of `w` is at least the cap of `v`.
    (monotone : maxEffectiveBalanceAtFork preset f v ≤
      maxEffectiveBalanceAtFork preset f w)
    -- If the effective balance of `v` is at most its cap, so is that of `w`.
    (bound : v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v →
      w.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f w)
    -- Writing `w` at the index `i` takes `s` to `t`.
    (ok : s.setValidator i w = .ok t)
    -- If `v` is slashed with an assigned exit epoch, so is `w`, with the same withdrawable epoch.
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    -- With a positive withdrawal delay, a newly slashed `w` has an assigned exit epoch.
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        -- Its withdrawable epoch is at least `EPOCHS_PER_SLASHINGS_VECTOR` after the current one.
        (getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    -- An assigned activation epoch of `v` stays.
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _; rfl)
    -- An unslashed `v` that has exited and is withdrawable keeps its flag and both epochs.
    (retired : v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    -- An assigned exit stays, and `w` has compounding credentials only if `v` had them.
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch = v.exitEpoch ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨rfl, id⟩) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t :=
  CapStep.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt]) monotone bound
    (by rwa [← setValidator_eq_setValidatorAt]) kept newly assigned retired frozen

private theorem CapStep.increase {f : Fork} {s t : BeaconState preset f}
    {i amount : UInt64} (ok : increaseBalance s i amount = .ok t) : CapStepR config s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact CapStepR.data rfl

private theorem CapStep.decrease {f : Fork} {s t : BeaconState preset f}
    {i amount : UInt64} (ok : decreaseBalance s i amount = .ok t) : CapStepR config s t := by
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  exact CapStepR.data rfl

private theorem preKeyCharge_decrease {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {index amount : UInt64}
    (ok : decreaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  have growth := preKeyCharge_balance candidate (s := s)
    (t := s.putBalance index.toNat inside
      (Uint64.saturatingSub s.balances.data[index.toNat] amount)) rfl (fun _ => 0) ?_
  · simpa only [Nat.add_zero] using growth
  · intro j
    by_cases equal : index.toNat = j
    · subst j
      simp only [BeaconState.putBalance,
        Array.getElem?_set, ↓reduceIte, Option.map_some, Option.getD_some,
        Array.getElem?_eq_getElem inside, Uint64.toNat_saturatingSub, Nat.add_zero]
      omega
    · simp only [BeaconState.putBalance,
        Array.getElem?_set, equal, ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem preKeyCharge_increase {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {index amount : UInt64}
    (ok : increaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
      if j = index.toNat then amount.toNat else 0 := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  apply preKeyCharge_balance candidate (s := s)
    (t := s.putBalance index.toNat inside (s.balances.data[index.toNat] + amount)) rfl
    (fun j => if j = index.toNat then amount.toNat else 0)
  intro j
  by_cases equal : j = index.toNat
  · subst j
    simp only [BeaconState.putBalance, Array.getElem?_set, ↓reduceIte,
      Option.map_some, Option.getD_some, Array.getElem?_eq_getElem inside,
      UInt64.toNat_add, Nat.mod_eq_of_lt fits, Nat.le_refl]
  · simp only [BeaconState.putBalance, Array.getElem?_set, Ne.symm equal, equal,
      ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem preKeyCharge_increase_assigned {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {index amount : UInt64}
    (assigned : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : increaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j = preKeyCharge candidate s j := by
  obtain ⟨inside, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  intro j
  by_cases equal : index.toNat = j
  · subst j
    unfold preKeyCharge
    simp only [BeaconState.putBalance]
    split
    · cases found : s.validators.data[index.toNat]? with
      | none => rfl
      | some v => simp only [Option.map_some, assigned v found, ↓reduceIte, Option.getD_some]
    · rfl
  · simp only [preKeyCharge, BeaconState.putBalance, Array.getElem?_set, equal, ↓reduceIte]

private theorem preKeyCharge_consolidations {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (candidate : Nat → Bool) (sources : AssignedTargets s)
    (ok : processPendingConsolidations s electra = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq ok
  let R := fun (a b : BeaconState preset f) =>
    a.validators.data = s.validators.data →
      b.validators.data = s.validators.data ∧
        ∀ j, preKeyCharge candidate b j ≤ preKeyCharge candidate a j
  have composed := passPendingConsolidations_of R
    (fun _ same => ⟨same, fun _ => Nat.le_refl _⟩)
    (fun one two same => by
      obtain ⟨middle, first⟩ := one same
      obtain ⟨last, second⟩ := two middle
      exact ⟨last, fun j => (second j).trans (first j)⟩)
    (fun entry => entry ∈ (s.pendingConsolidations electra).data.toList)
    (fun {a lowered raised entry source balance} member _ _ debit credit same => by
      have downRegistry := decreaseBalance_validators debit
      have upRegistry := increaseBalance_validators credit
      refine ⟨(congrArg (·.data) (upRegistry.trans downRegistry)).trans same, ?_⟩
      have assigned : ∀ v, lowered.validators.data[entry.targetIndex.toNat]? = some v →
          v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
        intro v read
        obtain ⟨w, located, active⟩ := sources electra entry member entry.targetIndex
          (by simp)
        rw [downRegistry, same, located, Option.some.injEq] at read
        subst v
        exact active
      intro j
      rw [preKeyCharge_increase_assigned candidate assigned credit j]
      exact preKeyCharge_decrease candidate debit j)
    (fun _ member => member) passed
  exact (composed.2 rfl).2

/-- Record writes compare only the live reserve or its permanent assignment charge. -/
private theorem preKeyCharge_setValidatorAt
    -- Two states, the candidates, and the validators `v` before and `w` after one write.
    {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {i : Nat} {v w : Validator}
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- Writing `w` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i w = .ok t)
    -- The effective balance of `w` is that of `v`.
    (effective : w.effectiveBalance = v.effectiveBalance)
    -- The cap of `w` is the cap of `v`.
    (cap : maxEffectiveBalanceAtFork preset f w = maxEffectiveBalanceAtFork preset f v)
    -- If `v` has an assigned activation epoch, so does `w`.
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- If only `w` is assigned, the effective balance of `v` is at least `MAX_EFFECTIVE_BALANCE`.
    (reserve : v.activationEpoch = FAR_FUTURE_EPOCH →
      w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance) :
    -- The charge of each position does not grow.
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j
  by_cases equal : j = i
  · subst j
    have read := getValidatorAt_eq_ok_iff.mp found
    simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, ↓reduceIte, Option.map_some, Option.getD_some, read]
    by_cases chosen : candidate i = true
    · simp only [chosen, ↓reduceIte]
      by_cases before : v.activationEpoch = FAR_FUTURE_EPOCH
      · by_cases after : w.activationEpoch = FAR_FUTURE_EPOCH
        · simp only [before, after, ↓reduceIte, effective, cap, Nat.le_refl]
        · simp only [before, after, ↓reduceIte]
          exact (UInt64.le_iff_toNat_le.mp (reserve before after)).trans (Nat.le_max_left _ _)
      · simp only [before, assigned before, ↓reduceIte, Nat.le_refl]
    · simp only [chosen, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  · simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm equal, ↓reduceIte, Nat.le_refl]

private theorem preKeyCharge_setAssigned {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {i : ValidatorIndex} {v w : Validator}
    (found : getValidator s i = .ok v) (set : s.setValidator i w = .ok t)
    (before : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (after : w.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ j, preKeyCharge candidate t j = preKeyCharge candidate s j := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  intro j
  by_cases equal : i.toNat = j
  · subst j
    simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, read, Option.map_some, before, after, ↓reduceIte,
      Option.getD_some]
  · simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, equal, ↓reduceIte]

private theorem CapStepR.exit {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨v, found, unchanged | ⟨unassigned, queued, epoch, withdrawal, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact ⟨CapStepR.refl _, id, fun _ => id, (fun _ _ => Nat.le_refl _), id⟩
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    have cache : queued.proposerLookahead = s.proposerLookahead := by
      obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (CapStepR.data (congrArg (·.data) same)
        (frame_exitEpochAndUpdateChurnAtFork queue).slot cache
        (by
          obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
          exact fun _ _ => id)).trans
        (CapStep.setValidator (v := v)
          (by rw [getValidator_of_validators_eq same]; exact found)
          (by exact UInt64.le_refl _) (by exact id) set
          (fun _ assigned => False.elim (assigned unassigned))
          (retired := by
            intro assigned _ _
            have later := exitEpochAndUpdateChurnAtFork_lt queue
            have epochSame := (frame_exitEpochAndUpdateChurnAtFork queue).slot
            have bound := UInt64.le_iff_toNat_le.mp assigned
            rw [getCurrentEpoch, epochSame, ← getCurrentEpoch, unassigned] at bound
            have limit := epoch.toNat_lt
            change 18446744073709551615 ≤ _ at bound
            omega)
          (frozen := fun assigned => False.elim (assigned unassigned)))
    · intro held
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      have middle := held.transfer (congrArg (·.data) same)
        (fun _ _ b _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
      have foundAt : getValidatorAt queued i.toNat = .ok v := by
        rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]
        exact found
      rw [setValidator_eq_setValidatorAt] at set
      apply middle.setValidatorAt foundAt set
      intro pending
      obtain ⟨_, eligible, unslashed⟩ := held i.toNat v (getValidator_eq_ok_iff.mp found) pending
      exact ⟨pending, UInt64.le_refl _, eligible, unslashed⟩
    · intro c held witness entry member
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      have queueSame : queued.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
        obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      obtain ⟨old, read, assigned, active⟩ := held witness entry
        (by simpa [BeaconState.putValidator, queueSame] using member)
      have epochSame : getCurrentEpoch queued = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, (frame_exitEpochAndUpdateChurnAtFork queue).slot]
      have later := fun reach => UInt64.le_trans (active reach) (UInt64.le_of_eq epochSame.symm)
      by_cases equal : entry.validatorIndex.toNat = i.toNat
      · have eq := Option.some.inj ((getValidator_eq_ok_iff.mp found).symm.trans (equal ▸ read))
        subst old
        exact ⟨{ v with exitEpoch := epoch, withdrawableEpoch := withdrawal },
          by simp [BeaconState.putValidator,
          Serialization.Ssz.RootedForkList.data_set, equal], assigned, later⟩
      · exact ⟨old, by simpa [BeaconState.putValidator,
          Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set,
          (Ne.symm equal), same] using read, assigned, later⟩
    · intro candidate j
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      have step := preKeyCharge_setValidatorAt candidate
        (s := queued) (t := t) (i := i.toNat) (v := v)
        (w := { v with exitEpoch := epoch, withdrawableEpoch := withdrawal })
        (by rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]; exact found)
        (by rwa [← setValidator_eq_setValidatorAt]) rfl rfl id
        (fun pending assigned => (assigned pending).elim) j
      simpa only [preKeyCharge, same, balances] using step
    · intro held
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      have middle := held.transfer (t := queued)
        (by simp only
          [getCurrentEpoch, (frame_exitEpochAndUpdateChurnAtFork queue).slot, UInt64.le_refl])
        (congrArg (·.data) same)
        (fun _ _ b _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
      exact middle.setValidatorAt_kept
        (i := i.toNat) (v := v)
        (w := { v with exitEpoch := epoch, withdrawableEpoch := withdrawal })
        (by rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]; exact found)
        (by rwa [← setValidator_eq_setValidatorAt]) rfl rfl rfl

private theorem CapStep.slash
    -- Two states, the index `i` of the slashed validator and an optional whistleblower.
    {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    -- The validator at `i` is slashable at the current epoch.
    (slashable : ∀ v, getValidator s i = .ok v →
      isSlashableValidator v (getCurrentEpoch s) = true)
    -- Slashing `i` takes `s` to `t`.
    (ok : slashValidator config s i whistleblower = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned validators.
      (UnassignedEligibleBalance s →
        -- This needs the validator at `i` to have an assigned activation epoch.
        (∃ w, s.validators.data[i.toNat]? = some w ∧
          w.activationEpoch ≠ FAR_FUTURE_EPOCH) → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  -- The writes after the whistleblower is paid keep every field that these facts read.
  rw [run.result_writes]
  obtain ⟨exitedState, v, withdrawal, marked, _, _, slashings, _, _, _, _, last,
    exited, found, summed, set,
    _, _, _, lowered, _, _, raised, paid⟩ := run
  have assigned (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
      v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    obtain ⟨old, read, unchanged | ⟨_, queued, epoch, withdrawable, _, add, written⟩⟩ :=
      initiateValidatorExit_ok exited
    · rw [unchanged.2] at found
      have eq := Except.ok.inj (read.symm.trans found)
      exact eq ▸ unchanged.1
    · obtain ⟨inside, rfl⟩ := setValidator_ok written
      simp only [getValidator, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_self,
        Except.ok.injEq] at found
      subst v
      intro far
      have sum := Base.Uint64.addChecked_ok_iff.mp add
      change epoch = FAR_FUTURE_EPOCH at far
      rw [far] at sum
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rw [farNat] at sum
      omega
  -- The slashed key is unslashed before the slashing, so only an unslashed key reaches the write.
  have unslashed : v.slashed = false := by
    obtain ⟨old, read, unchanged | ⟨_, queued, epoch, withdrawable, _, add, written⟩⟩ :=
      initiateValidatorExit_ok exited
    · rw [unchanged.2] at found
      obtain rfl := Except.ok.inj (read.symm.trans found)
      have live := slashable old read
      simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at live
      simpa using live.1.1
    · obtain ⟨inside, rfl⟩ := setValidator_ok written
      simp only [getValidator, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_self,
        Except.ok.injEq] at found
      subst v
      have live := slashable old read
      simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at live
      simpa using live.1.1
  have first := (CapStepR.exit exited).1.trans
    (CapStep.setValidator found (by exact UInt64.le_refl _) (by exact id) set
      (fun slashed _ => Bool.noConfusion (slashed.symm.trans unslashed))
      (fun delay _ _ => ⟨assigned delay, by
        have sum := Base.Uint64.addChecked_ok_iff.mp summed
        have epoch : getCurrentEpoch exitedState = getCurrentEpoch s := by
          rw [getCurrentEpoch, getCurrentEpoch, (frame_initiateValidatorExit exited).slot]
        change (getCurrentEpoch exitedState).toNat + _ ≤
          (max v.withdrawableEpoch withdrawal).toNat
        rw [epoch, UInt64.toNat_max]
        omega⟩)
      (retired := by
        intro assigned flag withdrawn
        have epochSame : getCurrentEpoch exitedState = getCurrentEpoch s := by
          rw [getCurrentEpoch, getCurrentEpoch, (frame_initiateValidatorExit exited).slot]
        rw [epochSame] at withdrawn
        obtain ⟨old, read, unchanged | ⟨far, queued, epoch, withdrawal', queue, add, written⟩⟩ :=
          initiateValidatorExit_ok exited
        · rw [unchanged.2] at found
          obtain rfl := Except.ok.inj (read.symm.trans found)
          have live := slashable old read
          simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at live
          exact (UInt64.not_le.mpr live.2 withdrawn).elim
        · obtain ⟨inside, rfl⟩ := setValidator_ok written
          simp only [getValidator, BeaconState.putValidator,
            Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_self,
            Except.ok.injEq] at found
          subst v
          exact False.elim (by
            have later := exitEpochAndUpdateChurnAtFork_lt queue
            have sum := Base.Uint64.addChecked_ok_iff.mp add
            have withdrawn := UInt64.le_iff_toNat_le.mp withdrawn
            change withdrawal'.toNat ≤ _ at withdrawn
            omega)))
  have second := (CapStep.decrease (config := config) lowered).trans
    ((CapStep.increase raised).trans (CapStep.increase paid))
  have total := first.trans ((CapStepR.data (s := marked)
    (t := { marked with slashings })).trans second)
  have funding (held : UnassignedEligibleBalance s)
      (active : ∃ w, s.validators.data[i.toNat]? = some w ∧
        w.activationEpoch ≠ FAR_FUTURE_EPOCH) : UnassignedEligibleBalance last := by
    obtain ⟨old, located, assigned⟩ := active
    obtain ⟨afterExit, read, life⟩ :=
      (registryLifecycle_initiateValidatorExit exited).validators i.toNat old located
    have equal := Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found))
    subst afterExit
    have notFar : v.activationEpoch ≠ FAR_FUTURE_EPOCH :=
      (life.activationEpoch assigned) ▸ assigned
    have foundAt := found
    rw [getValidator_eq_getValidatorAt] at foundAt
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    have funded := ((CapStepR.exit exited).2.1 held).setValidatorAt foundAt setAt
      (fun far => (notFar far).elim)
    have markedAssigned : ∀ w, marked.validators.data[i.toNat]? = some w →
        w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      intro w located
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self, Option.some.injEq] at located
      subst w
      exact notFar
    have slashingFunded := funded.transfer (t := { marked with slashings }) rfl
      (fun _ _ b _ _ read low => ⟨b, read, low⟩)
    exact ((slashingFunded.decrease markedAssigned lowered).increase raised).increase paid
  have partials (c : Prop) (held : PartialsAt c s) : PartialsAt c last := by
    have exitedHeld := (CapStepR.exit exited).2.2.1 c held
    have markedHeld := exitedHeld.setValidator found set (fun _ => rfl)
    have slashingHeld : PartialsAt c { marked with slashings } := markedHeld
    exact ((slashingHeld.decrease lowered).increase raised).increase paid
  have scheduled (held : ScheduledFree s) : ScheduledFree last := by
    have active : v.activationEpoch ≤ getCurrentEpoch exitedState := by
      obtain ⟨old, read, life⟩ :=
        (registryLifecycle_initiateValidatorExit exited).validators i.toNat
          _ (getValidator_eq_ok_iff.mp ((initiateValidatorExit_ok exited).choose_spec.1))
      have live := slashable _ ((initiateValidatorExit_ok exited).choose_spec.1)
      have assigned := assigned_of_slashable live
      simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at live
      have eq := Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found))
      subst old
      rw [life.activationEpoch assigned, getCurrentEpoch,
        (frame_initiateValidatorExit exited).slot]
      exact live.1.2
    have markedHeld := ((CapStepR.exit exited).2.2.2.2 held).setValidatorAt
      (w := { v with slashed := true, withdrawableEpoch := max v.withdrawableEpoch withdrawal })
      (by simpa only [setValidator_eq_setValidatorAt] using set)
      (fun future _ => (UInt64.not_le.mpr future active).elim)
    have slashingHeld : ScheduledFree { marked with slashings } := markedHeld
    have markedActive : ∀ w,
        ({ marked with slashings } : BeaconState preset f).validators.data[i.toNat]? = some w →
        w.activationEpoch ≤ getCurrentEpoch { marked with slashings } := by
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      intro w located
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self, Option.some.injEq] at located
      subst w
      exact active
    exact ((slashingHeld.decrease markedActive lowered).increase raised).increase paid
  exact ⟨total.trans (CapStepR.data rfl), (fun held active =>
    (funding held active).transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)), partials,
    fun held => (scheduled held).transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem preKeyCharge_add {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {key : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} (matched : BalancesMatch s)
    (ok : addValidatorToRegistry s key credentials amount = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
      if j = s.validators.data.size then amount.toNat else 0 := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have sizes : s.balances.data.size = s.validators.data.size := matched
  intro j
  by_cases equal : j = s.validators.data.size
  · subst j
    have funded : (getValidatorFromDeposit preset f key credentials amount).effectiveBalance.toNat ≤
        amount.toNat := by
      change (min (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT) _).toNat ≤ amount.toNat
      rw [UInt64.toNat_min]
      apply (Nat.min_le_left _ _).trans
      exact UInt64.le_iff_toNat_le.mp (UInt64.sub_le (Base.Uint64.mod_le _ _))
    simp only [preKeyCharge, validators, balances, Array.getElem?_push,
      sizes, ↓reduceIte, Option.map_some, Option.getD_some]
    split
    · change max (getValidatorFromDeposit preset f key credentials amount).effectiveBalance.toNat
        (min amount.toNat _) ≤ _
      omega
    · omega
  · simp only [preKeyCharge, validators, balances, Array.getElem?_push,
      sizes, equal, ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem CapStep.add {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s key credentials amount = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) := by
  have data := addValidatorToRegistry_validators_eq_push ok
  have partials : t.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
    obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
    rfl
  have forward : getCurrentEpoch s ≤ getCurrentEpoch t := by
    rw [getCurrentEpoch, getCurrentEpoch, addValidatorToRegistry_slot ok]
    exact UInt64.le_refl _
  refine ⟨?_, (fun matched held => held.add matched ok), fun _ held =>
    held.transfer (.append data) forward (fun _ _ member => partials ▸ member)⟩
  refine {
    capped := ?_
    monotone := ?_
    forward := ?_
    forks := ?_
    proposers := ?_
    targetsAt := ?targetsAt
    retired := ?_
    withdrawal := ?_
    appended := ?_
    frozen := ?_ }
  · intro capped v member
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · exact capped v old
    · unfold getValidatorFromDeposit
      exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_min]; exact Nat.min_le_right _ _)
  · intro i v found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨v, ?_, UInt64.le_refl _⟩
    simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using found
  · rw [getCurrentEpoch, getCurrentEpoch, addValidatorToRegistry_slot ok]
    exact UInt64.le_refl _
  · exact Nat.le_refl _
  · have cache : t.proposerLookahead = s.proposerLookahead := by
      obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
      rfl
    intro held fulu i member
    rw [cache] at member
    obtain ⟨v, found, assigned⟩ := held fulu i member
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    exact ⟨v, by simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using found,
      assigned⟩
  · intro i v w before after _ flag _
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have read : t.validators.data[i]? = some v := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    obtain rfl := Option.some.inj (read.symm.trans after)
    exact ⟨flag, rfl, rfl⟩
  · intro i v w before after
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have read : t.validators.data[i]? = some v := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    have eq := Option.some.inj (read.symm.trans after)
    subst w
    exact ⟨fun flag assigned => ⟨flag, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩

  · intro _ j w outside after slashed
    rw [data] at after
    simp only [Array.getElem?_push] at after
    split at after
    · cases after
      simp [getValidatorFromDeposit] at slashed
    · have inside := (Array.getElem?_eq_some_iff.mp after).1
      omega
  · intro i v w before after _
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have read : t.validators.data[i]? = some v := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    obtain rfl := Option.some.inj (read.symm.trans after)
    exact ⟨rfl, id⟩
  case targetsAt =>
    have queue : t.pendingConsolidations = s.pendingConsolidations := by
      obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
      rfl
    intro _ held
    exact held.transfer (.append data) forward (fun _ _ member => queue ▸ member)

private theorem preKeyCharge_deposit_growth
    -- Two states, the candidates and a pending deposit.
    {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {deposit : PendingDeposit}
    -- The balances of `s` match its registry.
    (matched : BalancesMatch s)
    -- Applying the pending deposit takes `s` to `t`.
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    -- The balance of each position does not shrink.
    ∀ j, ((s.balances.data[j]?.map UInt64.toNat).getD 0) ≤
        ((t.balances.data[j]?.map UInt64.toNat).getD 0) ∧
      -- Its charge grows by at most the growth of its balance.
      preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
        (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
          ((s.balances.data[j]?.map UInt64.toNat).getD 0)) := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨index, raised⟩ | ⟨_, added⟩
  · exact fun _ => ⟨Nat.le_refl _, by simp⟩
  · have growth := preKeyCharge_increase candidate raised
    obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    intro j
    have bound := growth j
    by_cases equal : j = index.toNat
    · subst j
      simp only [BeaconState.putBalance, Array.getElem?_set, ↓reduceIte,
        Option.map_some, Option.getD_some, Array.getElem?_eq_getElem inside,
        UInt64.toNat_add, Nat.mod_eq_of_lt fits] at bound ⊢
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · simp only [BeaconState.putBalance, Array.getElem?_set, Ne.symm equal,
        equal, ↓reduceIte, Nat.add_zero] at bound ⊢
      exact ⟨Nat.le_refl _, by simpa using bound⟩
  · have growth := preKeyCharge_add candidate matched added
    obtain ⟨_, balances⟩ := addValidatorToRegistry_push added matched
    have sizes : s.balances.data.size = s.validators.data.size := matched
    intro j
    have bound := growth j
    by_cases equal : j = s.validators.data.size
    · subst j
      simp only [balances, Array.getElem?_push, sizes, ↓reduceIte,
        Array.getElem?_eq_none (by omega : s.balances.data.size ≤ s.validators.data.size),
        Option.map_none, Option.getD_none, Option.map_some, Option.getD_some] at bound ⊢
      exact ⟨Nat.zero_le _, by simpa using bound⟩
    · simp only [balances, Array.getElem?_push, sizes, equal, ↓reduceIte,
        Nat.add_zero] at bound ⊢
      exact ⟨Nat.le_refl _, by simpa using bound⟩

private theorem CapStep.deposit {f : Fork} {s t : BeaconState preset f}
    {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ⟨CapStepR.refl _, fun _ => id, fun _ => id, fun _ => id⟩
  · exact ⟨CapStep.increase raised, (fun _ held => held.increase raised),
      (fun _ held => held.increase raised), fun _ held => held.increase raised⟩
  · exact ⟨(CapStep.add added).1, (CapStep.add (config := config) added).2.1,
      (CapStep.add (config := config) added).2.2,
      fun matched held => held.add matched added⟩

private theorem CapStep.applyDeposit
    -- Two states, and the key, credentials, amount and signature of a deposit.
    {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    -- The deposit takes `s` to `t`.
    (ok : Consensus.applyDeposit config checks s key credentials amount signature = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- If the balances match the registry, it keeps the funding and threshold of unassigned keys.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- From Electra, if the balances match the registry, no charge grows.
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- If the balances match the registry, it keeps the reserve of each scheduled key.
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, ok⟩
  · exact ⟨CapStepR.refl _, fun _ => id, fun _ => id, (fun _ _ _ _ => Nat.le_refl _),
      fun _ => id⟩
  · exact ⟨CapStepR.data rfl, (fun _ held => held.transfer rfl
      (fun _ _ b _ _ read low => ⟨b, read, low⟩)), fun _ => id, (fun _ _ _ _ => Nat.le_refl _),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · exact ⟨(CapStep.add added).1.trans (CapStepR.data rfl), (fun matched held =>
      ((CapStep.add (config := config) added).2.1 matched held).transfer rfl
        (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      (CapStep.add (config := config) added).2.2, (fun _ matched candidate i => by
        have growth := preKeyCharge_add candidate matched added i
        simpa only [preKeyCharge, UInt64.toNat_zero, ite_self, Nat.add_zero] using growth),
      fun matched held => (held.add matched added).reframe (Nat.le_refl _)
        (Nat.le_refl _) rfl rfl⟩
  · obtain ⟨step, funded, partials, scheduled⟩ := CapStep.deposit ok
    exact ⟨step, funded, partials, (fun electra => absurd electra (Nat.not_le_of_lt early)),
      scheduled⟩

private theorem CapStepR.processDeposit
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is before Heze.
    {before : f < .hegota}
    -- The deposit `deposit` comes from a block.
    {deposit : Deposit}
    -- The deposit takes `s` to `t`.
    (ok : processDeposit config checks before s deposit = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- If the balances match the registry, it keeps the funding and threshold of unassigned keys.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- From Electra, if the balances match the registry, no charge grows.
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- If the balances match the registry, it keeps the reserve of each scheduled key.
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact ⟨(CapStepR.data (s := s)
    (t := { s with eth1DepositIndex := fun _ => next })).trans
      (CapStep.applyDeposit credited).1, (fun matched held =>
        (CapStep.applyDeposit (config := config) credited).2.1 matched
          (held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩))),
      (CapStep.applyDeposit (config := config) credited).2.2.1,
      (fun electra matched candidate i =>
        (CapStep.applyDeposit (config := config) credited).2.2.2.1 electra matched candidate i),
      fun matched held => (CapStep.applyDeposit (config := config) credited).2.2.2.2 matched
        (held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl)⟩

private theorem CapStep.registryEntry {f : Fork} {s t : BeaconState preset f}
    {i : Nat} (ok : updateRegistryEntry config s i = .ok t) :
    CapStepR config s t ∧
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (ScheduledFree s → ScheduledFree t) := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, queued, queue, marked, set, ok⟩ := ok
  have preserved : queued.activationEpoch = v.activationEpoch ∧
      (queued.effectiveBalance = v.effectiveBalance ∧
      queued.withdrawalCredentials = v.withdrawalCredentials) ∧
      (queued.slashed = v.slashed ∧ queued.exitEpoch = v.exitEpoch ∧
        queued.withdrawableEpoch = v.withdrawableEpoch) := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queue
    exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨epoch, same, records⟩ := preserved
  have cap : maxEffectiveBalanceAtFork preset f queued =
      maxEffectiveBalanceAtFork preset f v := by
    simp only [maxEffectiveBalanceAtFork, getMaxEffectiveBalance,
      hasCompoundingWithdrawalCredential, same.2]
    rfl
  have first := CapStep.setValidatorAt (config := config) found
    (by rw [cap]; exact UInt64.le_refl _) (by simp only [same.1, cap]; exact id) set
    (by simp only [records.1, records.2.1, records.2.2];
        exact fun flag assigned => ⟨flag, assigned, trivial⟩)
    (by intro _ unslashed slashed
        exact Bool.noConfusion (unslashed.symm.trans (records.1.symm.trans slashed)))
    (by intro _; exact epoch)
    (by simp only [records.1, records.2.1, records.2.2];
        exact fun _ flag _ => ⟨flag, trivial, trivial⟩)
    (frozen := fun _ => ⟨records.2.1, fun compound => by
      unfold hasCompoundingWithdrawalCredential at compound ⊢
      rwa [same.2] at compound⟩)
  have funded (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
      (held : UnassignedEligibleBalance s) : UnassignedEligibleBalance marked := by
    apply held.setValidatorAt found set
    intro pending
    have before : v.activationEpoch = FAR_FUTURE_EPOCH := epoch ▸ pending
    obtain ⟨_, eligible, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) before
    obtain ⟨effective, _, flags, floor⟩ := queueForActivation_eligibility activation eligible queue
    exact ⟨before, UInt64.le_of_eq effective, floor, flags.trans unslashed⟩
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    obtain ⟨last, retained, _, _, scheduled⟩ := CapStepR.exit exited
    exact ⟨first.trans last, (fun activation held => retained (funded activation held)),
      fun held => scheduled (held.setValidatorAt_kept found set epoch same.1 records.1)⟩
  · cases ok
    exact ⟨first, funded, fun held => held.setValidatorAt_kept found set epoch same.1 records.1⟩

private theorem CapStep.activate {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v : Validator} (found : getValidator s i = .ok v)
    (far : v.activationEpoch = FAR_FUTURE_EPOCH)
    (ok : activateValidator s i = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH → UnassignedEligibleBalance s →
        ScheduledFree s → ScheduledFree t) := by
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨old, read, _, _, set⟩ := ok
  obtain rfl : old = v := Except.ok.inj (read.symm.trans found)
  refine ⟨CapStep.setValidator found (by exact UInt64.le_refl _) (by exact id) set
    (assigned := fun assigned => (assigned far).elim), ?_, ?_⟩
  · intro held
    rw [setValidator_eq_setValidatorAt] at set
    apply held.setValidatorAt (by simpa only [getValidator_eq_getValidatorAt] using found) set
    intro _
    obtain ⟨_, eligible, unslashed⟩ := held i.toNat old
      (by simpa only [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff] using found) far
    exact ⟨far, UInt64.le_refl _, eligible, unslashed⟩
  · intro eligible funded held
    rw [setValidator_eq_setValidatorAt] at set
    apply held.setValidatorAt set
    intro _ _
    obtain ⟨balance, minimum, unslashed⟩ := funded i.toNat old
      (getValidator_eq_ok_iff.mp found) far
    exact ⟨minimum eligible, fun _ => balance, unslashed⟩

private theorem CapStep.registryElectra
    -- Two states, an activation epoch and a position `i`.
    {f : Fork} {s t : BeaconState preset f}
    {epoch : Epoch} {i : Nat}
    -- From Electra, the registry update of the position `i`, with that activation epoch, gives `t`.
    (ok : updateRegistryEntryElectra config epoch s i = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume unassigned keys keep funding and threshold, and a finalized epoch not far future.
      (UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        -- Then no charge grows.
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- Under those two conditions, the scheduled keys keep their activation reserve.
      (s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH → UnassignedEligibleBalance s →
        ScheduledFree s → ScheduledFree t) := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    refine ⟨CapStep.setValidatorAt found (by exact UInt64.le_refl _)
      (by exact id) set, ?_, (fun _ held =>
        held.transfer (.setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩)
          (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
          (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)), ?_,
      fun _ _ held => held.setValidatorAt_kept found set rfl rfl rfl⟩
    · intro activation held
      apply held.setValidatorAt found set
      intro pending
      obtain ⟨_, _, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) pending
      refine ⟨pending, UInt64.le_refl _, fun _ => ?_, unslashed⟩
      have queued : isEligibleForActivationQueue preset f v = true := by assumption
      simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queued
      split at queued
      · exact UInt64.le_trans activation (of_decide_eq_true queued.2)
      · exact UInt64.le_of_eq (beq_iff_eq.mp queued.2).symm
    · intro _ _ candidate
      exact preKeyCharge_setValidatorAt candidate found set rfl rfl id
        (fun pending assigned => (assigned pending).elim)
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact ⟨(CapStepR.exit exited).1, (fun _ => (CapStepR.exit exited).2.1),
      (CapStepR.exit (config := config) exited).2.2.1,
      fun _ _ => (CapStepR.exit (config := config) exited).2.2.2.1,
      fun _ _ => (CapStepR.exit (config := config) exited).2.2.2.2⟩
  split at ok
  · have set := liftAccessor_ok.mp ok
    refine ⟨CapStep.setValidatorAt found (by exact UInt64.le_refl _) (by exact id) set
      (assigned := fun assigned => (assigned (activationEpoch_of_isEligibleForActivation
        (by assumption))).elim), ?_, (fun _ held =>
          held.transfer (.setValidatorAt found set
            ⟨fun assigned => (assigned (activationEpoch_of_isEligibleForActivation
              (by assumption))).elim, fun _ => rfl⟩)
            (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
            (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)), ?_, ?_⟩
    · intro _ held
      apply held.setValidatorAt found set
      intro _
      have pending := activationEpoch_of_isEligibleForActivation (by assumption)
      obtain ⟨_, eligible, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) pending
      exact ⟨pending, UInt64.le_refl _, eligible, unslashed⟩
    · intro held finite candidate
      have eligible : isEligibleForActivation s v = true := by assumption
      have pending := activationEpoch_of_isEligibleForActivation eligible
      apply preKeyCharge_setValidatorAt candidate found set rfl rfl
        (fun assigned => (assigned pending).elim)
      intro _ _
      apply (held i v (getValidatorAt_eq_ok_iff.mp found) pending).2.1
      have low : v.activationEligibilityEpoch ≤ s.finalizedCheckpoint.epoch := by
        simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
        exact eligible.1
      intro equal
      have strict := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt low finite)
      rw [equal] at strict
      omega
    · intro finite funded held
      have eligible : isEligibleForActivation s v = true := by assumption
      have pending := activationEpoch_of_isEligibleForActivation eligible
      apply held.setValidatorAt set
      intro _ _
      obtain ⟨⟨b, read, low⟩, minimum, unslashed⟩ :=
        funded i v (getValidatorAt_eq_ok_iff.mp found) pending
      have low' : v.activationEligibilityEpoch ≤ s.finalizedCheckpoint.epoch := by
        simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
        exact eligible.1
      have notFar : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH := by
        intro equal
        have strict := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt low' finite)
        rw [equal] at strict
        omega
      exact ⟨minimum notFar, fun _ => ⟨b, read, low⟩, unslashed⟩
  · cases ok; exact ⟨CapStepR.refl _, fun _ => id, fun _ => id, fun _ _ _ _ => Nat.le_refl _,
      fun _ _ => id⟩

private theorem CapStepR.registry
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The registry updates take `s` to `t`.
    (ok : processRegistryUpdates config s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- From Electra, under that bound, no charge grows.
      (.pectra ≤ f → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- It needs unassigned keys with funding and threshold and a finalized epoch not far future.
        UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- Under that bound and those two conditions, scheduled keys keep their activation reserve.
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        UnassignedEligibleBalance s → ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (.pectra ≤ f → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      UnassignedEligibleBalance a → a.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
      ∀ (candidate : Nat → Bool) j, preKeyCharge candidate b j ≤ preKeyCharge candidate a j) ∧
    b.finalizedCheckpoint = a.finalizedCheckpoint ∧
    (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
      UnassignedEligibleBalance a → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => id, fun _ => id, (fun _ _ _ _ _ _ => Nat.le_refl _), rfl,
      fun _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, (fun activation => two.2.1 activation ∘ one.2.1 activation),
      fun c => two.2.2.1 c ∘ one.2.2.1 c,
      (fun electra activation held finite candidate j =>
        (two.2.2.2.1 electra activation (one.2.1 activation held)
          (by rw [one.2.2.2.2.1]; exact finite) candidate j).trans
          (one.2.2.2.1 electra activation held finite candidate j)),
      two.2.2.2.2.1.trans one.2.2.2.2.1,
      fun activation finite funded held => two.2.2.2.2.2 activation
        finite (one.2.1 activation funded)
        (one.2.2.2.2.2 activation finite funded held)⟩
  suffices held : R s t from
    ⟨held.1, held.2.1, held.2.2.1, held.2.2.2.1, held.2.2.2.2.2⟩
  by_cases electra : .pectra ≤ f
  · exact processRegistryUpdates_invariant_of_electra electra (R s)
      (fun _ _ _ _ _ previous edge => trans previous
        ⟨(CapStep.registryElectra edge).1, (CapStep.registryElectra edge).2.1,
          (CapStep.registryElectra edge).2.2.1,
          (fun _ _ => (CapStep.registryElectra edge).2.2.2.1),
          (frame_updateRegistryEntryElectra edge).finalized,
          fun _ finite funded held => (CapStep.registryElectra edge).2.2.2.2
            (by rw [previous.2.2.2.2.1]; exact finite) funded held⟩)
      (refl s) ok
  · obtain ⟨middle, _, updated, _, activated⟩ :=
      processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
    have before : f < .glamsterdam :=
      Nat.lt_trans (Nat.lt_of_not_le electra) (by decide)
    have small : middle.validators.data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (middle.validators.size_le before) (UInt64.toNat_lt _)
    have first : R s middle := foldlM_ok_invariant (R s)
      (fun _ _ _ previous edge => trans previous
        ⟨(CapStep.registryEntry edge).1, (CapStep.registryEntry edge).2.1,
          (fun _ _ later => (electra later).elim),
          (fun later => (electra later).elim),
          (frame_updateRegistryEntry edge).finalized,
          fun _ _ _ => (CapStep.registryEntry edge).2.2⟩) (refl s) updated
    refine trans first
      (foldActivateValidator_of_queue R refl
        (fun one two => trans one two) ?_
        (List.Nodup.sublist (List.take_sublist _ _) (activationQueue_nodup small))
        (fun i member => ?_) activated)
    · intro a b i v original member located epoch found far ok
      refine ⟨(CapStep.activate found far ok).1,
        (fun _ => (CapStep.activate (config := config) found far ok).2.1),
        (fun _ _ later => (electra later).elim),
        (fun later => (electra later).elim),
        (frame_activateValidator ok).finalized, ?_⟩
      intro _ finite funded held
      apply (CapStep.activate (config := config) found far ok).2.2 ?_ funded held
      obtain ⟨position, queued, equal, read, eligible⟩ :=
        mem_activationQueue (List.mem_of_mem_take member)
      have inside := (Array.getElem?_eq_some_iff.mp read).1
      have exactIndex : i.toNat = position := by
        have fits : position < UInt64.size := by change position < 2 ^ 64; omega
        rw [← equal, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
      have same : original = queued := Except.ok.inj
        (located.symm.trans (by simp [getValidator, exactIndex, read]))
      have low : original.activationEligibilityEpoch ≤ middle.finalizedCheckpoint.epoch := by
        subst queued
        simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
        exact eligible.1
      have finiteMiddle : middle.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH := by
        rw [first.2.2.2.2.1]
        exact finite
      intro farEpoch
      rw [epoch] at farEpoch
      have lt := UInt64.lt_of_le_of_lt low finiteMiddle
      rw [farEpoch] at lt
      exact UInt64.lt_irrefl _ lt
    · obtain ⟨position, v, equal, found, eligible⟩ :=
        mem_activationQueue (List.mem_of_mem_take member)
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      have exactIndex : i.toNat = position := by
        have fits : position < UInt64.size := by
          change position < 2 ^ 64
          omega
        rw [← equal, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
      exact ⟨v, by simp [getValidator, exactIndex, found],
        activationEpoch_of_isEligibleForActivation eligible⟩

private theorem CapStep.excess
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and `i` is a validator index.
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    -- Queueing the excess active balance of `i` takes `s` to `t`.
    (ok : queueExcessActiveBalance s electra i = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s →
        -- This needs an unassigned `i` to have at most `MIN_ACTIVATION_BALANCE` effective balance.
        (∀ v, s.validators.data[i.toNat]? = some v →
          v.activationEpoch = FAR_FUTURE_EPOCH →
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        UnassignedEligibleBalance t) ∧
      -- The pending partial withdrawals stay.
      t.pendingPartialWithdrawals = s.pendingPartialWithdrawals ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s →
        -- This needs a scheduled `i` to have at most `MIN_ACTIVATION_BALANCE` effective balance.
        (∀ v, s.validators.data[i.toNat]? = some v →
          getCurrentEpoch s < v.activationEpoch → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        ScheduledFree t) := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps ok
  have frame := run.result_writes
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · have set := run.loweredOk above
    obtain ⟨_, lowered⟩ := setBalance_ok set
    -- The result keeps the registry of the lowered state and takes its balances.
    have validators : run.result.validators = run.lowered.validators := by
      rw [frame, lowered]
      rfl
    have balances : run.result.balances = run.lowered.balances := by
      rw [run.balances_result, ite_eq_left above]
    refine ⟨by rw [frame]; exact CapStepR.data rfl, ?_, by rw [frame], ?_⟩
    · intro held retained
      exact (held.setBalance retained set).transfer (by rw [validators])
        (fun _ _ b _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
    · intro held retained
      exact (held.setBalance (fun v found future assigned => retained v found future assigned)
        set).transfer (by rw [frame, lowered]; exact UInt64.le_refl _) (by rw [validators])
        (fun _ _ b _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
  -- Without an excess the state stays.
  · rw [run.result_of_not_lt above]
    exact ⟨CapStepR.refl _, fun held _ => held, rfl, fun held _ => held⟩

private theorem preKeyCharge_excess {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} (candidate : Nat → Bool)
    (ok : queueExcessActiveBalance s electra index = .ok t) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i := by
  apply preKeyCharge_notRaised candidate
    (congrArg (·.data) (queueExcessActiveBalance_validators ok))
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps ok
  -- The balance at the index becomes `min b MIN_ACTIVATION_BALANCE`, and every other stays.
  intro i amount located
  rw [run.getElem?_balances_result] at located
  split at located
  · rename_i equal
    subst equal
    rw [Option.some.injEq] at located
    subst amount
    rw [UInt64.min_def]
    split
    · exact ⟨run.balance, getBalance_eq_ok_iff.mp run.balanceOk, UInt64.le_refl _⟩
    · rename_i above
      exact ⟨run.balance, getBalance_eq_ok_iff.mp run.balanceOk,
        UInt64.le_of_lt (UInt64.not_le.mp above)⟩
  · exact ⟨amount, located, UInt64.le_refl _⟩

private theorem CapStep.compounding
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and `i` is a validator index.
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Switching `i` to compounding credentials takes `s` to `t`.
    (ok : switchToCompoundingValidator s electra i = .ok t)
    -- The validator at `i` has no assigned exit epoch.
    (unassigned : ∀ v, s.validators.data[i.toNat]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- If `i` has an assigned activation epoch, unassigned keys keep funding and threshold.
      (UnassignedEligibleBalance s →
        (∀ v, s.validators.data[i.toNat]? = some v →
          v.activationEpoch ≠ FAR_FUTURE_EPOCH) → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- If `i` has an assigned activation epoch, no charge grows.
      ((∀ v, s.validators.data[i.toNat]? = some v →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH) → ∀ candidate j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- If `i` activated at or before the current epoch, scheduled keys keep their reserve.
      (ScheduledFree s → (∀ v, s.validators.data[i.toNat]? = some v →
        v.activationEpoch ≤ getCurrentEpoch s) → ScheduledFree t) := by
  obtain ⟨run, after⟩ := switchToCompoundingValidator_steps ok
  have found := run.validatorOk
  have set := run.switchedOk
  have queued : queueExcessActiveBalance run.switched electra i = .ok t := by
    rw [after]
    exact run.queuedOk
  -- Name the record that the switch reads and the state with the new credentials.
  generalize run.validator = v at found set
  generalize run.switched = middle at set queued
  obtain ⟨cap, funding, partials, scheduled⟩ := CapStep.excess (config := config) queued
  have step : CapStepR config s t := by
    apply CapStepR.trans (CapStep.setValidator found ?_ ?_ set
      (frozen := fun assigned => False.elim (assigned (unassigned v
        (getValidator_eq_ok_iff.mp found))))) cap
    · simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte,
        getMaxEffectiveBalance, hasCompoundingWithdrawalCredential,
        isCompoundingWithdrawalCredential]
      simp only [Vector.getElem_set_self, beq_self_eq_true, ↓reduceIte]
      by_cases h : (v.withdrawalCredentials[0] == COMPOUNDING_WITHDRAWAL_PREFIX[0]) = true
      · simp only [h]; exact UInt64.le_refl _
      · simp only [h]; exact order
    · intro bound
      apply UInt64.le_trans bound
      simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte,
        getMaxEffectiveBalance, hasCompoundingWithdrawalCredential,
        isCompoundingWithdrawalCredential]
      simp only [Vector.getElem_set_self, beq_self_eq_true, ↓reduceIte]
      by_cases h : (v.withdrawalCredentials[0] == COMPOUNDING_WITHDRAWAL_PREFIX[0]) = true
      · simp only [h]; exact UInt64.le_refl _
      · simp only [h]; exact order
  refine ⟨step, ?_, ?_, ?_, ?_⟩
  · intro held assigned
    have notFar := assigned v (getValidator_eq_ok_iff.mp found)
    have foundAt := found
    rw [getValidator_eq_getValidatorAt] at foundAt
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    apply funding (held.setValidatorAt foundAt setAt (fun far => (notFar far).elim))
    intro w located pending
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, Option.some.injEq] at located
    subst w
    exact (notFar pending).elim
  · intro _ held
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    exact (held.setValidator found set (fun _ => rfl)).transfer
      (.of_data (congrArg (·.data) (queueExcessActiveBalance_validators queued)))
      step.forward (fun _ _ member => by simpa [partials] using member)
  · intro assigned candidate j
    have active := assigned v (getValidator_eq_ok_iff.mp found)
    have charge := preKeyCharge_setAssigned candidate found set active active j
    exact (preKeyCharge_excess candidate queued j).trans (Nat.le_of_eq charge)
  · intro held active
    have foundAt := found
    rw [getValidator_eq_getValidatorAt] at foundAt
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    refine scheduled (held.setValidatorAt_kept foundAt setAt rfl rfl rfl) ?_
    intro w located future _
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, Option.some.injEq] at located
    subst w
    exact (UInt64.not_le.mpr future (active v (getValidator_eq_ok_iff.mp found))).elim

private theorem CapStepR.setEth1WithdrawalCredentials
    -- Two states, a position `i`, its validator `v` and an execution address.
    {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator} {address : ExecutionAddress}
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- Writing `v` with execution credentials for the address at `i` takes `s` to `t`.
    (set : s.setValidatorAt i
      { v with withdrawalCredentials := eth1WithdrawalCredentials address } = .ok t)
    -- The credentials of `v` start with the BLS prefix.
    (bls : v.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  have before : hasCompoundingWithdrawalCredential v = false := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, bls,
      BLS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
  have after : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials := eth1WithdrawalCredentials address } = false := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
      eth1WithdrawalCredentials_prefix, ETH1_ADDRESS_WITHDRAWAL_PREFIX,
        COMPOUNDING_WITHDRAWAL_PREFIX]
  have cap : maxEffectiveBalanceAtFork preset f
      { v with withdrawalCredentials := eth1WithdrawalCredentials address } =
      maxEffectiveBalanceAtFork preset f v := by
    simp only [maxEffectiveBalanceAtFork, getMaxEffectiveBalance, before, after]
  refine ⟨?_, ?_, (fun _ held => held.setValidatorAt found set (fun _ => rfl)), ?_,
    fun held => held.setValidatorAt_kept found set rfl rfl rfl⟩
  rotate_left
  · intro held
    apply held.setValidatorAt found set
    intro pending
    obtain ⟨_, eligible, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) pending
    exact ⟨pending, UInt64.le_refl _, eligible, unslashed⟩
  · intro candidate j
    exact preKeyCharge_setValidatorAt candidate found set rfl cap id
      (fun far assigned => (assigned far).elim) j
  · apply CapStep.setValidatorAt found (UInt64.le_of_eq cap.symm) ?_ set
      (frozen := fun _ => ⟨rfl, fun compound => Bool.noConfusion (after.symm.trans compound)⟩)
    simpa only [cap] using (id : v.effectiveBalance ≤
      maxEffectiveBalanceAtFork preset f v → _)

private theorem CapStepR.blsChange {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  exact CapStepR.setEth1WithdrawalCredentials
    (by simpa only [getValidator_eq_getValidatorAt] using run.validatorOk)
    (by simpa only [setValidator_eq_setValidatorAt] using run.nextOk) run.blsPrefix

private theorem CapStep.consolidate
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, with source and target indices and a source validator.
    {electra : .pectra ≤ f} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    -- The source index holds `source`.
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    -- The source has no assigned exit epoch.
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    -- The source has an assigned activation epoch.
    (sourceAssigned : source.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- That activation epoch is at or before the current epoch.
    (sourceActive : source.activationEpoch ≤ getCurrentEpoch s)
    -- The target has an assigned activation epoch at or before the current epoch.
    (target : ∃ v, s.validators.data[targetIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s)
    -- Queueing the consolidation takes `s` to `t`.
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  simp only [queueConsolidation, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, Base.Uint64.addChecked_ok_iff, pure, Except.pure] at ok
  obtain ⟨⟨churned, epoch⟩, churn, withdrawal, _, marked, set, pending, appended, ok⟩ := ok
  simp only [Except.ok.injEq] at ok
  subst ok
  have validators := (computeConsolidationEpochAndUpdateChurn_earliest churn).2.1
  have read : getValidator churned sourceIndex = .ok source := by
    rw [getValidator, validators, found]
  have partials : churned.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
    -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
    rfl
  have charge : ∀ candidate i, preKeyCharge candidate
      { marked with pendingConsolidations := fun _ => pending } i ≤ preKeyCharge candidate s i := by
    intro candidate i
    have step := preKeyCharge_setAssigned candidate read set sourceAssigned sourceAssigned i
    have balances : churned.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    simpa only [preKeyCharge, validators, balances] using Nat.le_of_eq step
  have forward : getCurrentEpoch s ≤ getCurrentEpoch churned := by
    rw [getCurrentEpoch, getCurrentEpoch,
      (frame_computeConsolidationEpochAndUpdateChurn churn).slot]
    exact UInt64.le_refl _
  refine ⟨?cap, ?funded, ?partials, charge, ?scheduled⟩
  case partials =>
    intro _ held
    have middle := held.transfer (.of_data (congrArg (·.data) validators)) forward
      (fun _ _ member => by simpa [partials] using member)
    exact (middle.setValidator read set (fun _ => rfl)).transfer (.of_data rfl)
      (UInt64.le_refl _) (fun _ _ member => member)
  case scheduled =>
    intro held
    have balances : churned.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have middle := held.transfer forward (congrArg (·.data) validators)
      (fun _ _ b _ _ _ located low => ⟨b, by rw [balances]; exact located, low⟩)
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    exact (middle.setValidatorAt_kept (v := source)
      (w := { source with exitEpoch := epoch, withdrawableEpoch := withdrawal })
      (by simpa only [getValidator_eq_getValidatorAt] using read) setAt rfl rfl rfl).transfer
      (UInt64.le_refl _) rfl (fun _ _ b _ _ _ located low => ⟨b, located, low⟩)
  case funded =>
    intro held
    have balances : churned.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have middle := held.transfer (congrArg (·.data) validators)
      (fun _ _ b _ _ located low => ⟨b, by rw [balances]; exact located, low⟩)
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    have retained := middle.setValidatorAt
      (by simpa only [getValidator_eq_getValidatorAt] using read) setAt (fun pending => by
        obtain ⟨_, eligible, unslashed⟩ := held sourceIndex.toNat source found pending
        exact ⟨pending, UInt64.le_refl _, eligible, unslashed⟩)
    exact retained.transfer rfl (fun _ _ b _ _ located low => ⟨b, located, low⟩)
  case cap =>
    have cache : churned.proposerLookahead = s.proposerLookahead := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have queue : churned.pendingConsolidations = s.pendingConsolidations := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have first := (CapStepR.data (config := config) (by rw [validators])
      (frame_computeConsolidationEpochAndUpdateChurn churn).slot cache
      (fun fwd _ held => held.transfer (.of_data (congrArg (·.data) validators)) fwd
        (fun _ _ member => queue ▸ member))).trans
      (CapStep.setValidator read (by exact UInt64.le_refl _) (by exact id) set
        (fun _ assigned => False.elim (assigned far))
        (retired := by
          intro assigned _ _
          have sourceEpoch : getCurrentEpoch churned = getCurrentEpoch s := by
            rw [getCurrentEpoch, getCurrentEpoch,
              (frame_computeConsolidationEpochAndUpdateChurn churn).slot]
          have bound := UInt64.le_iff_toNat_le.mp assigned
          rw [sourceEpoch, far] at bound
          obtain ⟨run, -⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
          have checked := computeActivationExitEpoch_ok_iff.mp run.firstEpochOk
          have limit := run.firstEpoch.toNat_lt
          change 18446744073709551615 ≤ _ at bound
          omega)
        (frozen := fun assigned => False.elim (assigned far)))
    refine first.trans (CapStepR.data rfl rfl rfl ?_)
    intro _ c held witness entry member
    have data := appendWithinLimit_data appended
    change entry ∈ pending.data.toList at member
    rw [data, Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact held witness entry old
    · intro index named
      have located : ∃ v, s.validators.data[index.toNat]? = some v ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at named
        rcases named with rfl | rfl
        · exact ⟨source, found, sourceAssigned, sourceActive⟩
        · exact target
      obtain ⟨v, foundTarget, assigned, reached⟩ := located
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      by_cases eq : index.toNat = sourceIndex.toNat
      · have same := Option.some.inj (found.symm.trans (eq ▸ foundTarget))
        subst v
        refine ⟨{ source with exitEpoch := epoch, withdrawableEpoch := withdrawal }, ?_, assigned,
          fun _ => UInt64.le_trans reached forward⟩
        simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, eq]
      · refine ⟨v, ?_, assigned, fun _ => UInt64.le_trans reached forward⟩
        simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Array.getElem?_set, Ne.symm eq, validators] using foundTarget

private theorem CapStepR.consolidationRequest
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and `request` is a consolidation request.
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The request takes `s` to `t`.
    (ok : processConsolidationRequest config s electra request = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, validator, switch, switched⟩ |
    ⟨_, _, _, target, accepted, queued⟩
  · exact ⟨CapStepR.refl _, id, fun _ => id, fun _ _ => Nat.le_refl _, id⟩
  · have valid := switch.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at valid
    have read {v} (found : s.validators.data[index.toNat]? = some v) : v = validator :=
      Option.some.inj (found.symm.trans switch.found)
    obtain ⟨step, retained, partials, charge, scheduled⟩ := CapStep.compounding order switched
      fun v found => read found ▸ valid.2
    have assigned : ∀ v, s.validators.data[index.toNat]? = some v →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH := fun v found =>
      assigned_of_active (epoch := getCurrentEpoch s) (read found ▸ valid.1.2)
    have active : ∀ v, s.validators.data[index.toNat]? = some v →
        v.activationEpoch ≤ getCurrentEpoch s := fun v found =>
      activationLe_of_active (e := getCurrentEpoch s) (read found ▸ valid.1.2)
    exact ⟨step, (fun held => retained held assigned), partials, charge assigned,
      fun held => scheduled held active⟩
  · exact CapStep.consolidate accepted.sourceAt accepted.sourceStays
      (assigned_of_active (epoch := getCurrentEpoch s) accepted.sourceActive)
      (activationLe_of_active (e := getCurrentEpoch s) accepted.sourceActive)
      ⟨target, accepted.targetAt,
        assigned_and_le_of_active (epoch := getCurrentEpoch s) accepted.targetActive⟩ queued

private theorem CapStep.partialWithdrawal
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, with a validator index `i` and a validator `v`.
    {electra : .pectra ≤ f} {i : ValidatorIndex} {v : Validator}
    -- The request asks for `amount`, and `owed` is the amount already pending for `i`.
    {amount owed : Gwei}
    -- The partial withdrawal request of `i` takes `s` to `t`.
    (ok : requestPartialWithdrawal config s electra i v amount owed = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s →
        -- This needs `i` to be assigned, and reached when `c` holds.
        (∃ w, s.validators.data[i.toNat]? = some w ∧
          w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (c → w.activationEpoch ≤ getCurrentEpoch s)) →
        PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨middle, _⟩, churned, _, _, pending, appended, rfl⟩ := ok
    have validators := (computeExitEpochAndUpdateChurn_earliest churned).2.1
    have queue : middle.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      rfl
    have balances : middle.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      rfl
    have forward : getCurrentEpoch s ≤ getCurrentEpoch middle := by
      rw [getCurrentEpoch, getCurrentEpoch, (frame_computeExitEpochAndUpdateChurn churned).slot]
      exact UInt64.le_refl _
    refine ⟨?_, ?_, ?_, fun candidate i => Nat.le_of_eq
      (preKeyCharge_same candidate (congrArg (·.data) validators) balances i), ?_⟩
    · exact CapStepR.data (by rw [validators])
        (frame_computeExitEpochAndUpdateChurn churned).slot
        (by
          obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
          rfl)
        (by
          obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
          exact fun _ _ => id)
    · intro held
      apply held.transfer (congrArg (·.data) validators)
      intro j w b found far read low
      have balances : middle.balances = s.balances := by
        obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
        rfl
      exact ⟨b, by simpa [balances] using read, low⟩
    · intro c held assigned witness entry member
      change entry ∈ pending.data.toList at member
      rw [appendWithinLimit_data appended, Array.toList_push,
        List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · obtain ⟨w, read, far, active⟩ := held witness entry (by simpa [queue] using old)
        exact ⟨w, by simpa [validators] using read, far,
          fun reach => UInt64.le_trans (active reach) forward⟩
      · obtain ⟨w, read, far, active⟩ := assigned
        exact ⟨w, by simpa [validators] using read, far,
          fun reach => UInt64.le_trans (active reach) forward⟩
    · intro held
      apply held.transfer forward (congrArg (·.data) validators)
      intro j w b found far assigned read low
      exact ⟨b, by simpa [balances] using read, low⟩
  · cases ok; exact ⟨CapStepR.refl _, id, fun _ held _ => held, fun _ _ => Nat.le_refl _, id⟩

private theorem CapStepR.withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, v, _, accepted, withdrawn⟩
  · exact ⟨CapStepR.refl _, id, fun _ => id, fun _ _ => Nat.le_refl _, id⟩
  · exact CapStepR.exit exited
  · -- The requesting validator may make a request, so it is active.
    obtain ⟨step, funded, retained, charge, scheduled⟩ := CapStep.partialWithdrawal withdrawn
    exact ⟨step, funded, fun c held => retained c held ⟨v, accepted.found,
      assigned_and_reached_of_active (isActiveValidator_of_canRequestWithdrawal accepted.allowed)⟩,
      charge, scheduled⟩

private theorem CapStep.depositRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  exact ⟨CapStepR.data rfl, fun held => held.transfer rfl
    (fun _ _ b _ _ read low => ⟨b, read, low⟩), fun _ => id, fun _ _ => Nat.le_refl _,
    fun held => held.transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem CapStep.requests
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The block body is `body`, and the fork `f` is Electra or later and before Gloas.
    {body : BeaconBlockBody preset f} {electra : .pectra ≤ f ∧ f < .glamsterdam}
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The execution requests of the body take `s` to `t`.
    (ok : processExecutionRequests config s body electra = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a := ⟨CapStepR.refl a, id, fun _ => id, fun _ _ => Nat.le_refl _, id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, two.2.1 ∘ one.2.1, fun c => two.2.2.1 c ∘ one.2.2.1 c,
      fun candidate i => (two.2.2.2.1 candidate i).trans (one.2.2.2.1 candidate i),
      two.2.2.2.2 ∘ one.2.2.2.2⟩
  exact processExecutionRequests_step_of R refl trans
    (fun ok => CapStep.depositRequest ok)
    (fun ok => CapStepR.withdrawalRequest ok)
    (fun ok => CapStepR.consolidationRequest order ok) ok

private theorem preKeyCharge_slash {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (candidate : Nat → Bool) (proposers : AssignedProposers s)
    (ok : slashValidator config s index none = .ok t) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i := by
  obtain ⟨run, result⟩ := slashValidator_ok ok
  have markCharge := preKeyCharge_setValidatorAt candidate
    (v := run.validator) (w := { run.validator with
      slashed := true
      withdrawableEpoch := max run.validator.withdrawableEpoch run.withdrawable })
    (by simpa only [getValidator_eq_getValidatorAt] using run.validatorOk)
    (by simpa only [setValidator_eq_setValidatorAt] using run.markedOk) rfl rfl id
    (fun far assigned => (assigned far).elim)
  have exitedProposers := (CapStepR.exit run.exitedOk).1.proposers proposers
  have markedProposers : AssignedProposers run.marked := exitedProposers.transfer
    (.setValidator run.validatorOk run.markedOk ⟨fun _ => rfl, fun _ => rfl⟩) (fun late => ⟨late, by
      obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
      rw [marked]
      rfl⟩)
  have loweredProposers : AssignedProposers run.lowered :=
    (CapStep.decrease (config := config) run.loweredOk).proposers markedProposers
  have assigned : ∀ v, run.lowered.validators.data[run.proposer.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro v read
    obtain ⟨w, named, active⟩ := loweredProposers.selected run.proposerOk
    obtain rfl := Option.some.inj (named.symm.trans read)
    exact active
  have first := preKeyCharge_increase_assigned candidate assigned run.raisedOk
  have second := preKeyCharge_increase_assigned candidate (by
    intro v read
    apply assigned v
    simpa only [increaseBalance_validators run.raisedOk, Option.getD_none] using read)
    run.whistleblowerPaidOk
  -- From Gloas the result also cancels payments of builders, which no charge reads.
  rw [result, run.result_writes]
  intro i
  change preKeyCharge candidate run.whistleblowerPaid i ≤ _
  have down := preKeyCharge_decrease candidate run.loweredOk i
  have markedCharge := markCharge i
  have exitedCharge := (CapStepR.exit run.exitedOk).2.2.2.1 candidate i
  rw [second i, first i]
  exact down.trans (markedCharge.trans exitedCharge)

private theorem CapStepR.proposerSlashing
    -- Two states and a proposer slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing}
    -- The proposer slashing takes `s` to `t`.
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- If the proposers of the lookahead have assigned activation epochs, no charge grows.
      (AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  have slashed := slashValidator_of_processProposerSlashing ok
  obtain ⟨step, retained, partials, scheduled⟩ := CapStep.slash (fun w read => by
    obtain rfl := Except.ok.inj (run.proposerOk.symm.trans read)
    exact run.slashable) slashed
  exact ⟨step, (fun held => retained held
    ⟨_, getValidator_eq_ok_iff.mp run.proposerOk, assigned_of_slashable run.slashable⟩), partials,
    (fun proposers candidate => preKeyCharge_slash candidate proposers slashed),
    scheduled⟩

private theorem CapStep.attesterSlashing_of
    -- Two states and an attester slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    -- A relation between two states of the fork.
    (R : BeaconState preset f → BeaconState preset f → Prop)
    -- The relation is reflexive.
    (refl : ∀ a, R a a)
    -- The relation is transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- It holds across the slashing of a slashable validator, with no whistleblower.
    (each : ∀ {a b : BeaconState preset f} {index : ValidatorIndex},
      (∀ v, getValidator a index = .ok v →
        isSlashableValidator v (getCurrentEpoch a) = true) →
      slashValidator config a index none = .ok b → R a b)
    -- The attester slashing takes `s` to `t`.
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- The relation holds from `s` to `t`.
      R s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  refine foldlM_slashIfSlashable_rel (fun a b => CapStepR config a b ∧
    (UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ R a b)
    (fun a => ⟨CapStepR.refl a, id, fun _ => id, refl a⟩)
    (fun one two => ⟨one.1.trans two.1, two.2.1 ∘ one.2.1, fun c => two.2.2.1 c ∘ one.2.2.1 c,
      trans one.2.2.2 two.2.2.2⟩) (fun {middle _ i _} found slashable slashed => ?_) folded
  have readSlashable : ∀ w, getValidator middle i = .ok w →
      isSlashableValidator w (getCurrentEpoch middle) = true := by
    intro w read
    obtain rfl := Except.ok.inj (found.symm.trans read)
    exact slashable
  obtain ⟨step, retained, partials, _⟩ := CapStep.slash readSlashable slashed
  exact ⟨step, (fun held => retained held
    ⟨_, getValidator_eq_ok_iff.mp found, assigned_of_slashable slashable⟩),
    partials, each readSlashable slashed⟩

private theorem CapStepR.attesterSlashing
    -- Two states and an attester slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    -- The attester slashing takes `s` to `t`.
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- If the proposers of the lookahead have assigned activation epochs, no charge grows.
      (AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  have whole := CapStep.attesterSlashing_of
    (fun a b => CapStepR config a b ∧
      (AssignedProposers a → ∀ candidate i,
        preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
      (ScheduledFree a → ScheduledFree b))
    (fun a => ⟨CapStepR.refl a, (fun _ _ _ => Nat.le_refl _), id⟩)
    (fun one two => ⟨one.1.trans two.1,
      fun proposers candidate i =>
        (two.2.1 (one.1.proposers proposers) candidate i).trans
          (one.2.1 proposers candidate i), two.2.2 ∘ one.2.2⟩)
    (fun slashable slashed => ⟨(CapStep.slash slashable slashed).1,
      (fun proposers candidate => preKeyCharge_slash candidate proposers slashed),
      (CapStep.slash (config := config) slashable slashed).2.2.2⟩) ok
  exact ⟨whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.2⟩

private theorem preKeyCharge_attestation {f : Fork} {s t : BeaconState preset f}
    {parentSlot : Slot} {attestation : Attestation preset f}
    (altair : .altair ≤ f) (candidate : Nat → Bool) (matched : BalancesMatch s)
    (proposers : AssignedProposers s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  have registry := congrArg (·.data) (processAttestation_registry ok).1
  rw [processAttestation_of_altair altair] at ok
  obtain ⟨_, _, _, proposer, _, _, _, chosen, _, _, _, balances⟩ :=
    processAttestationAltair_balance ok
  apply preKeyCharge_of_live_balances candidate registry matched
  intro i v found pending balance read
  obtain ⟨final, located, value⟩ := balances i balance read
  have different : proposer.toNat ≠ i := by
    intro equal
    obtain ⟨w, named, assigned⟩ := proposers.selected chosen
    rw [equal, found, Option.some.injEq] at named
    subst w
    exact assigned pending
  have same : final = balance := by
    apply UInt64.toNat_inj.mp
    simpa only [different, ↓reduceIte, Nat.add_zero] using value
  exact same ▸ located

private theorem preKeyCharge_sync
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f} {aggregate : SyncAggregate preset}
    -- The function `candidate` selects the positions whose charge counts.
    (candidate : Nat → Bool)
    -- The balances of `s` match its registry.
    (matched : BalancesMatch s)
    -- Each validator with a key of the current sync committee has an assigned activation epoch.
    (assigned : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.pubkey = key →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- From Fulu, each proposer of the lookahead has an assigned activation epoch.
    (proposers : AssignedProposers s)
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- The charge of each position stays.
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  obtain ⟨_, _, members, proposer, _, _, mapped, chosen, balances⟩ :=
    processSyncAggregate_balance ok
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  apply preKeyCharge_of_live_balances candidate (by rw [shape]) matched
  intro i v found pending balance read
  obtain ⟨final, located, value⟩ := balances i balance read
  have apart : ∀ member ∈ (members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      member.1.toNat ≠ i := by
    intro member inside
    apply sync_member_not_unassigned mapped found
      (fun key keyed equal => assigned key keyed i v found equal.symm pending)
    exact (List.of_mem_zip (by simpa only [Array.toList_zip] using inside)).1
  have same : final = balance := by
    apply UInt64.toNat_inj.mp
    rw [value]
    apply List.foldlRecOn (motive := fun n : Nat => n = balance.toNat)
      (members.zip aggregate.syncCommitteeBits.bits.toArray).toList _ rfl
    intro amount previous member inside
    by_cases signed : member.2 = true
    · have different : proposer.toNat ≠ i := by
        intro equal
        obtain ⟨w, named, active⟩ := proposers.selected (chosen ⟨member, inside, signed⟩)
        rw [equal, found, Option.some.injEq] at named
        subst w
        exact active pending
      simpa only [signed, ↓reduceIte, apart member inside, different, Nat.add_zero] using previous
    · simpa only [signed, Bool.false_eq_true, ↓reduceIte, apart member inside] using previous
  exact same ▸ located

private theorem CapStep.withdrawals
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Capella or later.
    {capella : .shapella ≤ f}
    -- The execution payload `payload` exists only when the fork is before Gloas.
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- The withdrawal step takes `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume ordered activation, exit and withdrawable epochs, and assigned queued partials.
      (ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        -- Assume a current epoch below `FAR_FUTURE_EPOCH` and effective balances within caps.
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- The registry stays.
      t.validators.data = s.validators.data ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Assume ordered epochs, queued partials of keys activated by now, and capped balances.
      (ActivationExitOrder s → ExitsOrdered s → PartialsAt True s → EffectiveBalancesCapped s →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ b.validators.data = a.validators.data ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i)
  have applies {expected : ExpectedWithdrawals}
      (applied : applyExpectedWithdrawals s capella expected = .ok t) : R s t := by
    apply applyExpectedWithdrawals_of_updates R
      (fun a => ⟨CapStepR.refl a, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩)
      (fun one two => ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c,
        two.2.2.1.trans one.2.2.1,
        fun candidate i => (two.2.2.2 candidate i).trans (one.2.2.2 candidate i)⟩)
      (fun withdrawn => by
        obtain ⟨-, ⟨named, inside, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases withdrawn
        -- A withdrawal of a builder lowers only the balance of that builder.
        · exact ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩
        · rw [applyWithdrawal_eq withdrawn]
          exact ⟨CapStepR.data rfl, fun _ => id, rfl, fun candidate i => by
            simpa only [preKeyCharge, decreaseBalance_validators lowered] using
              preKeyCharge_decrease candidate lowered i⟩) _
      (fun _ _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩)
      (fun _ _ _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩) _ _
      (fun _ electra count => ⟨CapStepR.data rfl, fun _ held => held.drop electra count, rfl,
        fun _ _ => Nat.le_refl _⟩)
      applied
    all_goals exact fun _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩
  -- From Gloas a parent without a payload leaves the state; otherwise the expected ones apply.
  have kept : R s t := by
    unfold processWithdrawals at ok
    split at ok
    · split at ok
      · obtain ⟨expected, _, applied⟩ := bind_ok_iff.mp ok
        exact applies (liftAccessor_ok.mp applied)
      · cases ok
        exact ⟨CapStepR.refl s, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩
    · simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at ok
      obtain ⟨expected, _, _, _, applied⟩ := ok
      exact applies applied
  exact ⟨kept.1, kept.2.1, fun activation exits partials before capped held =>
    held.withdrawals_of_provenance activation exits partials kept.2.2.1 before capped ok,
    kept.2.2.1, kept.2.2.2, fun activation exits partials capped held =>
      held.withdrawals activation exits partials kept.2.2.1 capped ok⟩

private theorem CapStep.execution
    -- The states `s` and `t`, the engine and the block body are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {body : BeaconBlockBody preset f}
    -- The fork `f` is Bellatrix or later.
    {bellatrix : .bellatrix ≤ f}
    -- The execution part of the block takes `s` to `t`.
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume ordered activation, exit and withdrawable epochs, and assigned queued partials.
      (ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        -- Assume a current epoch below `FAR_FUTURE_EPOCH` and effective balances within caps.
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- The registry stays.
      t.validators.data = s.validators.data ∧
      -- The slot stays.
      t.slot = s.slot ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Assume ordered epochs, queued partials of keys activated by now, and capped balances.
      (ActivationExitOrder s → ExitsOrdered s → PartialsAt True s → EffectiveBalancesCapped s →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ b.validators.data = a.validators.data ∧
    b.slot = a.slot ∧
    (ActivationExitOrder a → ExitsOrdered a → AssignedPartials a →
      getCurrentEpoch a < FAR_FUTURE_EPOCH → EffectiveBalancesCapped a →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (ActivationExitOrder a → ExitsOrdered a → PartialsAt True a →
      EffectiveBalancesCapped a → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => id, rfl, rfl, (fun _ _ _ _ _ => id),
      (fun _ _ => Nat.le_refl _), fun _ _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    refine ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c, two.2.2.1.trans one.2.2.1,
      two.2.2.2.1.trans one.2.2.2.1, ?_,
      (fun candidate i => (two.2.2.2.2.2.1 candidate i).trans
        (one.2.2.2.2.2.1 candidate i)), ?_⟩
    · intro activation exits partials before capped held
      apply two.2.2.2.2.1
      · simpa only [ActivationExitOrder, one.2.2.1] using activation
      · simpa only [ExitsOrdered, one.2.2.1] using exits
      · exact (one.2.1 False partials.at).old
      · simpa only [getCurrentEpoch, one.2.2.2.1] using before
      · exact one.1.capped capped
      · exact one.2.2.2.2.1 activation exits partials before capped held
    · intro activation exits partials capped held
      apply two.2.2.2.2.2.2
      · simpa only [ActivationExitOrder, one.2.2.1] using activation
      · simpa only [ExitsOrdered, one.2.2.1] using exits
      · exact one.2.1 True partials
      · exact one.1.capped capped
      · exact one.2.2.2.2.2.2 activation exits partials capped held
  have whole : R s t := by
    apply processBlockExecution_of_writes R (refl _) (fun one two => trans one two)
      (fun withdrawn => by
        obtain ⟨step, partials, funded, same, charge, scheduled⟩ :=
          CapStep.withdrawals withdrawn
        exact ⟨step, partials, same, (frame_processWithdrawals withdrawn).slot, funded,
          charge, scheduled⟩)
      (fun _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, rfl, (fun _ _ _ _ _ held =>
        held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
        (fun _ _ => Nat.le_refl _),
        fun _ _ _ _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩) ok
  exact ⟨whole.1, whole.2.1, whole.2.2.2.2.1, whole.2.2.1, whole.2.2.2.1,
    whole.2.2.2.2.2⟩

/-- From Gloas, the payload of the parent keeps the caps, the queues and the reserves. -/
private theorem CapStepR.parentPayload
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Gloas or later, and `body` is a block body.
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The payload of the parent takes `s` to `t`.
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a := ⟨CapStepR.refl a, id, fun _ => id, fun _ _ => Nat.le_refl _, id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, two.2.1 ∘ one.2.1, fun c => two.2.2.1 c ∘ one.2.2.1 c,
      fun candidate i => (two.2.2.2.1 candidate i).trans (one.2.2.2.1 candidate i),
      two.2.2.2.2 ∘ one.2.2.2.2⟩
  -- A step that writes no validator, balance or queue of the validators keeps everything.
  have plain {a b : BeaconState preset f} (validators : b.validators = a.validators)
      (balances : b.balances = a.balances) (slot : b.slot = a.slot)
      (cache : b.proposerLookahead = a.proposerLookahead)
      (queue : b.pendingConsolidations = a.pendingConsolidations)
      (partials : b.pendingPartialWithdrawals = a.pendingPartialWithdrawals) : R a b :=
    have data := congrArg (·.data) validators
    have forward : getCurrentEpoch a ≤ getCurrentEpoch b := by
      rw [getCurrentEpoch, getCurrentEpoch, slot]
      exact UInt64.le_refl _
    ⟨CapStepR.data data slot cache
      (fun fwd _ held => held.transfer (.of_data data) fwd (fun _ _ member => queue ▸ member)),
      fun held => held.transfer data
        (fun _ _ amount _ _ read low => ⟨amount, by rw [balances]; exact read, low⟩),
      fun _ held => held.transfer (.of_data data) forward (fun _ _ member => partials ▸ member),
      fun candidate i => Nat.le_of_eq (by simp only [preKeyCharge, validators, balances]),
      fun held => held.reframe (by simp only [getCurrentEpoch, slot, Nat.le_refl])
        (by simp only [getCurrentEpoch, slot, Nat.le_refl]) data (congrArg (·.data) balances)⟩
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, -, rfl⟩
  · exact refl _
  · have settled := settleParentPayment_eq settledOk
    exact trans (plain (by rw [settled]) (by rw [settled]) (by rw [settled]) (by rw [settled])
        (by rw [settled]) (by rw [settled])) <|
      -- The requests run through the steps that the operations ran before Gloas.
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => CapStep.depositRequest ok)
        depositsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => CapStepR.withdrawalRequest ok)
        withdrawalsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => CapStepR.consolidationRequest order ok)
        consolidationsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
        exact plain rfl rfl rfl rfl rfl rfl) buildersOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
        exact plain rfl rfl rfl rfl rfl rfl) exitsOk)
        (plain rfl rfl rfl rfl rfl rfl)

private theorem CapStepR.block
    -- Two states, an execution engine and a block.
    {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume ordered activation, exit and withdrawable epochs, and assigned queued partials.
      (ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        -- Assume a current epoch below `FAR_FUTURE_EPOCH` and effective balances within caps.
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        -- Assume balances that match the registry, and distinct keys.
        BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- From Electra, assume proposers of the lookahead with assigned activation epochs.
      (.pectra ≤ f → AssignedProposers s →
        -- Assume balances that match the registry, and distinct keys.
        BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- Then no charge grows.
        ∀ candidate i,
          preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Assume ordered epochs, and queued partials of keys activated by now.
      (ActivationExitOrder s → ExitsOrdered s → PartialsAt True s →
        -- Assume capped effective balances, balances that match the registry, and distinct keys.
        EffectiveBalancesCapped s → BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              -- That activation epoch is at most the next epoch.
              v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1) →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s → ScheduledFree t) := by
  have same {a b : BeaconState preset f} (validators : b.validators = a.validators)
      (slot : b.slot = a.slot) (cache : b.proposerLookahead = a.proposerLookahead)
      (queue : b.pendingConsolidations = a.pendingConsolidations) :
      CapStepR config a b := CapStepR.data (congrArg (·.data) validators) slot cache
        (fun fwd _ held => held.transfer (.of_data (congrArg (·.data) validators)) fwd
          (fun _ _ member => queue ▸ member))
  -- From Gloas the payload of the parent may change the registry before the header.
  --
  -- So the relation keeps the order of activations and exits and the lifecycle of each validator.
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧ b.slot = a.slot ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    b.currentSyncCommittee = a.currentSyncCommittee ∧ BlockFrame a b ∧ RegistryLifecycle a b ∧
    (ActivationExitOrder a → ActivationExitOrder b) ∧
    (ActivationExitOrder a → ExitsOrdered a → AssignedPartials a →
      getCurrentEpoch a < FAR_FUTURE_EPOCH → EffectiveBalancesCapped a →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (ActivationExitOrder a → ExitsOrdered a → PartialsAt True a →
      EffectiveBalancesCapped a → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, rfl, fun _ => id, rfl, BlockFrame.refl a, .refl a, id,
      (fun _ _ _ _ _ => id), (fun _ _ => Nat.le_refl _), fun _ _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    obtain ⟨step, slot, partials, committee, frame, life, order, funded, charge, scheduled⟩ :=
      one
    obtain ⟨step', slot', partials', committee', frame', life', order', funded', charge',
      scheduled'⟩ := two
    refine ⟨step.trans step', slot'.trans slot, fun c => partials' c ∘ partials c,
      committee'.trans committee, frame.trans frame', life.trans life', order' ∘ order, ?_,
      fun candidate i => (charge' candidate i).trans (charge candidate i), ?_⟩
    · intro activation exits queue before capped held
      exact funded' (order activation) (frame.exitsOrdered exits) (partials False queue.at).old
        (by simpa only [getCurrentEpoch, slot] using before) (step.capped capped)
        (funded activation exits queue before capped held)
    · intro activation exits queue capped held
      exact scheduled' (order activation) (frame.exitsOrdered exits) (partials True queue)
        (step.capped capped) (scheduled activation exits queue capped held)
  have plain {a b : BeaconState preset f} (step : CapStepR config a b) (frame : BlockFrame a b)
      (registry : b.validators = a.validators) (slot : b.slot = a.slot)
      (balances : b.balances = a.balances)
      (partials : b.pendingPartialWithdrawals = a.pendingPartialWithdrawals)
      (committee : b.currentSyncCommittee = a.currentSyncCommittee := by rfl) : R a b :=
    have data := congrArg (·.data) registry
    ⟨step, slot,
      fun _ held => held.transfer (.of_data data) step.forward
        (fun _ _ member => partials ▸ member),
      committee, frame, .of_data data, fun held v member => held v (data ▸ member),
      fun _ _ _ _ _ held => held.transfer data
        (fun _ _ amount _ _ read low => ⟨amount, by rw [balances]; exact read, low⟩),
      (fun candidate i => Nat.le_of_eq (by simp only [preKeyCharge, registry, balances])),
      fun _ _ _ _ held => held.reframe (by simp only [getCurrentEpoch, slot, Nat.le_refl])
        (by simp only [getCurrentEpoch, slot, Nat.le_refl]) data
        (congrArg (·.data) balances)⟩
  have inputLaws : BlockInputLaws config checks R := {
    refl := refl
    trans := fun one two => trans one two
    parentPayload := fun paid => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.parentPayload order paid
      exact ⟨step, (frame_processParentExecutionPayload paid).slot, partials,
        funext fun altair => processParentExecutionPayload_currentSyncCommittee altair paid,
        frame_processParentExecutionPayload paid,
        registryLifecycle_processParentExecutionPayload paid,
        fun held => ActivationExitOrder.processParentExecutionPayload held paid,
        fun _ _ _ _ _ => funded, charge, fun _ _ _ _ => scheduled⟩
    header := fun headed => by
      have frame := frame_processBlockHeader headed
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact plain (same rfl rfl rfl rfl) frame rfl rfl rfl rfl
    execution := fun executed => by
      obtain ⟨step, partials, funded, registry, slot, charge, scheduled⟩ :=
        CapStep.execution executed
      exact ⟨step, slot, partials,
        funext fun altair => processBlockExecution_currentSyncCommittee altair executed,
        frame_processBlockExecution executed, .of_data registry,
        fun held v member => held v (registry ▸ member), funded, charge, scheduled⟩
    randao := fun revealed => by
      have frame := frame_processRandao revealed
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact plain (same rfl rfl rfl rfl) frame rfl rfl rfl rfl
    eth1 := fun voted => by
      have frame := frame_processEth1Data voted
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest] at frame ⊢
      exact plain (same rfl rfl rfl rfl) frame rfl rfl rfl rfl }
  let P := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (BalancesMatch a → UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (.pectra ≤ f → AssignedProposers a → BalancesMatch a →
      ∀ candidate i,
        preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (BalancesMatch a → ScheduledFree a → ScheduledFree b) ∧
    RegistryLifecycle a b
  have reflP (a) : P a a :=
    ⟨CapStepR.refl a, fun _ => id, id, fun _ => id,
      (fun _ _ _ _ _ => Nat.le_refl _), (fun _ => id), .refl _⟩
  have transP {a b c} (one : P a b) (two : P b c) : P a c :=
    ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c,
      two.2.2.1 ∘ one.2.2.1,
      (fun matched => two.2.2.2.1 (one.2.2.1 matched) ∘ one.2.2.2.1 matched),
      (fun electra proposers matched candidate i =>
        (two.2.2.2.2.1 electra (one.1.proposers proposers)
          (one.2.2.1 matched) candidate i).trans
          (one.2.2.2.2.1 electra proposers matched candidate i)),
      (fun matched => two.2.2.2.2.2.1 (one.2.2.1 matched) ∘ one.2.2.2.2.2.1 matched),
      one.2.2.2.2.2.2.trans two.2.2.2.2.2.2⟩
  have operationLaws : BlockOperationLaws config checks P := {
    refl := reflP
    trans := fun one two => transP one two
    proposerSlashing := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.proposerSlashing ok
      exact ⟨step, partials, (frame_processProposerSlashing ok).balancesMatch,
        fun _ => funded, fun _ proposers _ => charge proposers,
        fun _ => scheduled, registryLifecycle_processProposerSlashing ok⟩
    attesterSlashing := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.attesterSlashing ok
      exact ⟨step, partials, (frame_processAttesterSlashing ok).balancesMatch,
        fun _ => funded, fun _ proposers _ => charge proposers,
        fun _ => scheduled, registryLifecycle_processAttesterSlashing ok⟩
    attestation := fun attested => ⟨same (processAttestation_registry attested).1
      (frame_processAttestation attested).slot (processAttestation_proposerLookahead attested)
      (by
        by_cases electra : .pectra ≤ f
        · exact SamePendingQueue.attestation electra attested
        · funext witness; exact (electra witness).elim),
      fun _ held => held.attestation attested,
      (frame_processAttestation attested).balancesMatch,
      (fun _ held => held.attestation attested),
      (fun electra proposers matched candidate i => Nat.le_of_eq
        (preKeyCharge_attestation (Nat.le_trans (by decide) electra)
          candidate matched proposers attested i)),
      (fun _ held => held.attestation attested),
      registryLifecycle_processAttestation attested⟩
    deposit := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.processDeposit ok
      exact ⟨step, partials, (frame_processDeposit ok).balancesMatch, funded,
        fun electra _ matched => charge electra matched, scheduled,
        registryLifecycle_processDeposit ok⟩
    initiateValidatorExit := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.exit ok
      exact ⟨step, partials, (frame_initiateValidatorExit ok).balancesMatch,
        fun _ => funded, fun _ _ _ => charge, fun _ => scheduled,
        registryLifecycle_initiateValidatorExit ok⟩
    setValidatorAt := by
      intro _ _ _ _ _ _ found set bls written
      subst written
      obtain ⟨step, funded, partials, charge, scheduled⟩ :=
        CapStepR.setEth1WithdrawalCredentials found set bls
      exact ⟨step, partials, balancesMatch_of_sameSizes (sameSizes_setValidatorAt set),
        fun _ => funded, fun _ _ _ => charge, fun _ => scheduled,
        .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩⟩
    executionRequests := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStep.requests order ok
      exact ⟨step, partials, (frame_processExecutionRequests ok).balancesMatch,
        fun _ => funded, fun _ _ _ => charge, fun _ => scheduled,
        registryLifecycle_processExecutionRequests ok⟩ }
  let S := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b)
  obtain ⟨input, last, started, operated, synced, head, operations, tail⟩ :=
    processBlock_parts_of R P S (fun step => inputLaws.walk step)
      (fun ok => operationLaws.processOperations ok) (fun a => ⟨CapStepR.refl a, fun _ => id⟩)
      (fun ok => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
        exact ⟨same rfl rfl rfl rfl, fun _ => id⟩) ok
  obtain ⟨headStep, slot, headPartials, committee, headFrame, headLife, -, funded, charge,
    scheduled⟩ := head
  -- Each validator before the block keeps its key and any assigned activation at the input.
  have carried : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, input.validators.data[i]? = some w ∧ w.pubkey = v.pubkey ∧
        (v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) := by
    intro i v found
    obtain ⟨w, read, life⟩ := headLife.validators i v found
    obtain ⟨suffix, eq⟩ := headFrame.pubkeysPrefix
    have entry : (validatorKeys input)[i]? = (validatorKeys s)[i]? := by
      rw [← eq, List.getElem?_append_left]
      simpa [validatorKeys] using (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨w, read, ?_, life.activationEpoch⟩
    simpa [validatorKeys, List.getElem?_map, found, read] using entry
  have toInput (assigned : ∀ altair : .altair ≤ f,
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH) (altair : .altair ≤ f) :
      ∀ key ∈ (input.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), input.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro key member
    rw [committee] at member
    obtain ⟨i, v, found, keyed, active⟩ := assigned altair key member
    obtain ⟨w, read, pubkey, kept⟩ := carried i v found
    exact ⟨i, w, read, pubkey.trans keyed, by rw [kept active]; exact active⟩
  refine ⟨headStep.trans (operations.1.trans tail.1), fun c =>
    tail.2 c ∘ operations.2.1 c ∘ headPartials c, ?_, ?_, ?_⟩
  rotate_left
  · intro electra proposers matched unique assigned
    have inputMatched := (frame_operationsInput started).balancesMatch matched
    have operatedCharge := operations.2.2.2.2.1 electra (headStep.proposers proposers)
      inputMatched
    intro candidate i
    apply Nat.le_trans ?_ ((operatedCharge candidate i).trans (charge candidate i))
    split at synced
    · apply Nat.le_of_eq (preKeyCharge_sync candidate
        (operations.2.2.1 inputMatched) ?_
        (operations.1.proposers (headStep.proposers proposers)) synced i)
      exact property_of_key_provenance (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH)
        ((frame_processOperations operated).pubkeysDistinct
          ((frame_operationsInput started).pubkeysDistinct unique))
        (processOperations_syncCommittee_activation_assigned _ (toInput assigned _) operated)
    · cases synced; exact Nat.le_refl _
  · intro activation exits partials capped matched unique bounded held
    have inputHeld := scheduled activation exits partials capped held
    have lastHeld := operations.2.2.2.2.2.1
      ((frame_operationsInput started).balancesMatch matched) inputHeld
    have lastSlot : last.slot = s.slot := (frame_processOperations operated).slot.trans slot
    have lastBounded (altair : .altair ≤ f) :
        ∀ key ∈ (last.currentSyncCommittee altair).value.pubkeys.toList,
          ∃ (i : Nat) (v : Validator), last.validators.data[i]? = some v ∧ v.pubkey = key ∧
            v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
            v.activationEpoch.toNat ≤ (getCurrentEpoch last).toNat + 1 := by
      intro key member
      rw [processOperations_currentSyncCommittee altair operated, committee] at member
      obtain ⟨i, v, found, keyed, assigned, bound⟩ := bounded altair key member
      obtain ⟨u, inputFound, inputKey, inputKept⟩ := carried i v found
      obtain ⟨w, read, life⟩ := operations.2.2.2.2.2.2.validators i u inputFound
      have keys := (frame_processOperations operated).pubkeysPrefix
      have pubkey : w.pubkey = u.pubkey := by
        obtain ⟨suffix, eq⟩ := keys
        have entry : (validatorKeys last)[i]? = (validatorKeys input)[i]? := by
          rw [← eq, List.getElem?_append_left]
          simpa [validatorKeys] using (Array.getElem?_eq_some_iff.mp inputFound).1
        simpa [validatorKeys, List.getElem?_map, inputFound, read] using entry
      have activation : u.activationEpoch = v.activationEpoch := inputKept assigned
      have inputAssigned : u.activationEpoch ≠ FAR_FUTURE_EPOCH := by
        rw [activation]; exact assigned
      refine ⟨i, w, read, pubkey.trans (inputKey.trans keyed),
        by rw [life.activationEpoch inputAssigned, activation]; exact assigned, ?_⟩
      simpa only [life.activationEpoch inputAssigned, activation, getCurrentEpoch, lastSlot]
        using bound
    split at synced
    · exact lastHeld.sync
        ((frame_processOperations operated).pubkeysDistinct
          ((frame_operationsInput started).pubkeysDistinct unique)) (lastBounded _) synced
    · cases synced; exact lastHeld
  intro activation exits partials finite capped matched unique assigned held
  have inputFunded := funded activation exits partials finite capped held
  have lastFunded := operations.2.2.2.1 (frame_operationsInput started |>.balancesMatch matched)
    inputFunded
  split at synced
  · exact lastFunded.sync_of_provenance
      ((frame_processOperations operated).pubkeysDistinct
        ((frame_operationsInput started).pubkeysDistinct unique))
      (processOperations_syncCommittee_activation_assigned _ (toInput assigned _) operated)
      synced
  · cases synced
    exact lastFunded

private theorem CapStep.pending
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later.
    {electra : .pectra ≤ f}
    -- The pending deposits take `s` to `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- If the balances match the registry, it keeps the funding and threshold of unassigned keys.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- If the balances match the registry, each charge grows by at most the growth of its balance.
      (BalancesMatch s → ∀ (candidate : Nat → Bool) j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
          (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((s.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
      -- If the balances match the registry, it keeps the reserve of each scheduled key.
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (BalancesMatch a → UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (BalancesMatch a → ∀ (candidate : Nat → Bool) j,
      ((a.balances.data[j]?.map UInt64.toNat).getD 0) ≤
          ((b.balances.data[j]?.map UInt64.toNat).getD 0) ∧
        preKeyCharge candidate b j ≤ preKeyCharge candidate a j +
          (((b.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((a.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
    (BalancesMatch a → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, id, fun _ => id, fun _ => id, fun _ _ _ => ⟨Nat.le_refl _, by simp⟩,
      fun _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    refine ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
      (fun matched held => two.2.2.1 (one.2.1 matched) (one.2.2.1 matched held)),
      fun c => two.2.2.2.1 c ∘ one.2.2.2.1 c, ?_,
      fun matched held => two.2.2.2.2.2 (one.2.1 matched) (one.2.2.2.2.2 matched held)⟩
    intro matched candidate j
    obtain ⟨first, paid⟩ := one.2.2.2.2.1 matched candidate j
    obtain ⟨second, paid'⟩ := two.2.2.2.2.1 (one.2.1 matched) candidate j
    exact ⟨first.trans second, by omega⟩
  have passed : R s t := processPendingDeposits_of R refl (fun one two => trans one two)
    (fun credited => ⟨(CapStep.deposit credited).1,
      (applyPendingDeposit_kept credited).1, (CapStep.deposit credited).2.1,
      (CapStep.deposit (config := config) credited).2.2.1,
      fun matched candidate => preKeyCharge_deposit_growth candidate matched credited,
      (CapStep.deposit (config := config) credited).2.2.2⟩) (fun _ _ _ => by
      refine ⟨CapStepR.data rfl, id, ?_, fun _ => id,
        fun _ _ _ => ⟨Nat.le_refl _, by simp [preKeyCharge]⟩,
        ?_⟩
      · exact fun _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)
      · exact fun _ held => held.transfer (UInt64.le_refl _) rfl
          (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)) ok
  exact ⟨passed.1, passed.2.2.1,
    passed.2.2.2.1, fun matched candidate j => (passed.2.2.2.2.1 matched candidate j).2,
    passed.2.2.2.2.2⟩

/-- Rounding an effective balance cannot raise the capped Pre potential. -/
private theorem pre_effective_le {largest balance effective result : Gwei}
    (ok : updatedEffectiveBalance preset largest balance effective = .ok result) :
    max result.toNat (min balance.toNat largest.toNat) ≤
      max effective.toNat (min balance.toNat largest.toNat) := by
  rcases updatedEffectiveBalance_cases ok with rfl | rfl
  · exact Nat.le_refl _
  · have remainder : balance % preset.EFFECTIVE_BALANCE_INCREMENT ≤ balance :=
      Base.Uint64.mod_le _ _
    have rounded := UInt64.le_iff_toNat_le.mp (UInt64.sub_le remainder)
    simp only [UInt64.toNat_min]
    omega

private theorem preKeyCharge_effective {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {i : Nat} {v : Validator} {balance result : Gwei}
    (found : getValidatorAt s i = .ok v) (read : getBalanceAt s i = .ok balance)
    (updated : updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset f v)
      balance v.effectiveBalance = .ok result)
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j
  by_cases equal : j = i
  · subst j
    have atIndex := getValidatorAt_eq_ok_iff.mp found
    have atBalance := getBalanceAt_eq_ok_iff.mp read
    simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, ↓reduceIte, Option.map_some, Option.getD_some, atIndex, atBalance]
    by_cases chosen : candidate i = true
    · simp only [chosen, ↓reduceIte]
      split
      · exact pre_effective_le updated
      · exact Nat.le_refl _
    · simp only [chosen, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  · simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm equal, ↓reduceIte, Nat.le_refl]

private theorem CapStep.effective
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The effective balance updates take `s` to `t`.
    (ok : processEffectiveBalanceUpdates s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- Assume `MAX_EFFECTIVE_BALANCE` is a multiple of `EFFECTIVE_BALANCE_INCREMENT`.
      (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- Assume again an aligned `MAX_EFFECTIVE_BALANCE` that is at most every cap.
      (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- The keys scheduled after the next epoch of `s` keep their activation reserve.
        ScheduledFree s ((getCurrentEpoch s).toNat + 1) →
          ScheduledFree t ((getCurrentEpoch s).toNat + 1)) := by
  have result := processEffectiveBalanceUpdates_induction (fun t => CapStepR config s t ∧
    (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
      UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
    (∀ c, PartialsAt c s → PartialsAt c t) ∧
    (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
    t.slot = s.slot ∧
    (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
      ScheduledFree s ((getCurrentEpoch s).toNat + 1) →
        ScheduledFree t ((getCurrentEpoch s).toNat + 1))) ?_
    ⟨CapStepR.refl s, fun _ _ => id, fun _ => id, fun _ _ => Nat.le_refl _, rfl, fun _ _ => id⟩ ok
  exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2.2⟩
  next =>
  intro middle i final previous ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, balance, read, next, changed, set⟩ := ok
  refine ⟨?_, ?_, (fun c held => (previous.2.2.1 c held).transfer
    (.setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩)
    (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
    (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)),
    fun candidate j => (preKeyCharge_effective candidate found read changed set j).trans
      (previous.2.2.2.1 candidate j), ?_, ?_⟩
  · refine previous.1.trans (CapStep.setValidatorAt found ?_ ?_ set)
    · exact UInt64.le_refl _
    · intro bound
      have potential := pre_effective_le changed
      have capped := UInt64.le_iff_toNat_le.mp bound
      apply UInt64.le_iff_toNat_le.mpr
      change next.toNat ≤ (maxEffectiveBalanceAtFork preset f v).toNat
      omega
  · intro aligned caps held
    exact (previous.2.1 aligned caps held).effective aligned (fun v _ => caps v)
      found read changed set
  · obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact previous.2.2.2.2.1
  · intro aligned caps held
    have input : ScheduledFree middle ((getCurrentEpoch middle).toNat + 1) := by
      simpa only [getCurrentEpoch, previous.2.2.2.2.1] using
        previous.2.2.2.2.2 aligned caps held
    have output := input.effective aligned (fun v _ => caps v) found read changed set
    simpa only [getCurrentEpoch, previous.2.2.2.2.1] using output

private theorem epoch_stageSchedule_step
    -- The state `s` at the start of the epoch processing, and a stage `k` from `a` to `b`.
    {f : Fork} {s a b : BeaconState preset f}
    {k : EpochStage} {rest : List EpochStage}
    -- The stage `k` takes `a` to `b`.
    (edge : EpochStage.Edge config checks k a b)
    -- If the justification stage is still ahead, all stages are ahead and `a` is `s`.
    (first : EpochStage.justification ∈ k :: rest →
      k :: rest = EpochStage.epochStages ∧ a = s) :
    -- If the justification stage is still ahead after `k`, all stages are ahead and `b` is `s`.
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ b = s) ∧
      -- Assume the invariant of `s`, and a finalized epoch of `a` at most the current epoch of `s`.
      (Invariant s → a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s →
        -- Then the finalized epoch of `b` is at most that epoch too.
        b.finalizedCheckpoint.epoch ≤ getCurrentEpoch s) := by
  constructor
  · intro remains
    have stageSchedule := (first (List.mem_cons_of_mem k remains)).1
    simp only [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
      EpochStage.tailStages, List.cons_append, List.nil_append, List.cons.injEq] at stageSchedule
    obtain ⟨rfl, rfl⟩ := stageSchedule
    simp at remains
  · intro valid checkpoint
    by_cases justification : k = .justification
    · subst k
      have same := (first List.mem_cons_self).2
      subst a
      have result :=
        processJustificationAndFinalization_invariant valid.ordered valid.settled edge
      exact UInt64.le_trans result.1.1 (UInt64.le_trans result.1.2 result.2.2.1)
    · simpa only [(EpochStage.Edge.frame edge justification).finalized] using checkpoint

private theorem preKeyCharge_epochEdge
    -- The states `a` and `b` are of the fork `f`, and `k` is a stage of the epoch processing.
    {f : Fork} {a b : BeaconState preset f} {k : EpochStage}
    -- The stage `k` takes `a` to `b`.
    (edge : EpochStage.Edge config checks k a b)
    -- The stage `k` is not the stage of the pending deposits.
    (other : k ≠ .pendingDeposits)
    -- The fork `f` is Electra or later.
    (electra : .pectra ≤ f)
    -- The registry of `a` holds at most `2^64` validators.
    (indexable : a.RegistryIndexable)
    -- `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The unassigned validators of `a` keep their funding and threshold, and none is slashed.
    (held : UnassignedEligibleBalance a)
    -- From Electra, both ends of each queued consolidation of `a` have assigned activation epochs.
    (targets : AssignedTargets a)
    -- The finalized epoch of `a` is below `FAR_FUTURE_EPOCH`.
    (finite : a.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH)
    -- The function `candidate` selects the positions whose charge counts.
    (candidate : Nat → Bool) :
    -- No charge grows.
    ∀ i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i := by
  cases k
  case registry => exact (CapStepR.registry edge).2.2.2.1 electra activation held finite candidate
  case effectiveBalances => exact (CapStep.effective (config := config) edge).2.2.2.1 candidate
  case rewards =>
    exact fun i => Nat.le_of_eq (preKeyCharge_rewardsAltair candidate
      (Nat.le_trans (by decide) electra) indexable held edge i)
  case slashings => exact preKeyCharge_slashings candidate edge
  case pendingDeposits => exact (other rfl).elim
  case pendingConsolidations =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact preKeyCharge_consolidations candidate targets edge
  all_goals
    obtain ⟨validators, balances, _⟩ :=
      edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    exact fun i => Nat.le_of_eq
      (preKeyCharge_same candidate (congrArg (·.data) validators) balances i)

/-- Each epoch stage keeps caps and the indexed assignment provenance. -/
private theorem CapStep.epochEdge {f : Fork} {a b : BeaconState preset f} {k : EpochStage}
    (edge : EpochStage.Edge config checks k a b) :
    CapStepR config a b ∧ (∀ c, PartialsAt c a → PartialsAt c b) := by
  cases k
  case registry => exact ⟨(CapStepR.registry edge).1, (CapStepR.registry edge).2.2.1⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact ⟨(CapStep.pending edge).1, (CapStep.pending edge).2.2.1⟩
    · exact edge ▸ ⟨CapStepR.refl _, fun _ => id⟩
  case effectiveBalances =>
    exact ⟨(CapStep.effective edge).1, (CapStep.effective (config := config) edge).2.2.1⟩
  case rewards =>
    have step : CapStepR config a b :=
      CapStepR.data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))
      (by simp only [EpochStage.Edge] at edge; rw [processRewardsAndPenalties_frame edge])
      (by rw [processRewardsAndPenalties_frame edge])
      (fun fwd _ held => held.transfer (.of_data (congrArg (·.data)
        (edge.validators_eq ⟨nofun, nofun, nofun⟩))) fwd
        (fun _ _ member => (edge.samePendingQueue nofun) ▸ member))
    refine ⟨step, ?_⟩
    intro _ held
    apply held.transfer edge.registryLifecycle step.forward
    intro electra entry member
    rw [processRewardsAndPenalties_frame edge] at member
    exact member
  case slashings =>
    have step : CapStepR config a b :=
      CapStepR.data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))
      (by simp only [EpochStage.Edge] at edge; rw [processSlashings_frame edge])
      (by rw [processSlashings_frame edge])
      (fun fwd _ held => held.transfer (.of_data (congrArg (·.data)
        (edge.validators_eq ⟨nofun, nofun, nofun⟩))) fwd
        (fun _ _ member => (edge.samePendingQueue nofun) ▸ member))
    refine ⟨step, ?_⟩
    intro _ held
    apply held.transfer edge.registryLifecycle step.forward
    intro electra entry member
    rw [processSlashings_frame edge] at member
    exact member
  case pendingConsolidations =>
    have targets : getCurrentEpoch a ≤ getCurrentEpoch b →
        ∀ c, TargetsAt c a → TargetsAt c b := by
      intro fwd c held
      simp only [EpochStage.Edge] at edge
      split at edge
      · intro electra entry member index named
        obtain ⟨result, passed, _, queue⟩ := processPendingConsolidations_pass edge
        rw [queue] at member
        have before : entry ∈ (a.pendingConsolidations electra).data.toList :=
          List.mem_of_mem_drop member
        obtain ⟨v, found, assigned, active⟩ := held electra entry before index named
        exact ⟨v, by rw [(processPendingConsolidations_kept edge).1]; exact found, assigned,
          fun reach => UInt64.le_trans (active reach) fwd⟩
      · cases edge; exact held
    have step : CapStepR config a b := by
      refine CapStepR.data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))
        ?_ ?_ targets
      · simp only [EpochStage.Edge] at edge
        split at edge
        · exact (frame_processPendingConsolidations edge).slot
        · exact edge ▸ rfl
      · simp only [EpochStage.Edge] at edge
        split at edge
        · exact processPendingConsolidations_proposerLookahead edge
        · exact edge ▸ rfl
    refine ⟨step, ?_⟩
    · intro _ held
      apply held.transfer edge.registryLifecycle step.forward
      simp only [EpochStage.Edge] at edge
      split at edge
      · rw [processPendingConsolidations_pendingPartialWithdrawals edge]
        exact fun _ _ => id
      · cases edge; exact fun _ _ => id
  case proposerLookahead =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · have assigned := fun held => AssignedProposers.refresh held edge
      simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨{ CapStepR.data (s := a) (t := a) with
        proposers := assigned }, fun _ => id⟩
    · exact edge ▸ ⟨CapStepR.refl _, fun _ => id⟩
  all_goals
    suffices fields : b.proposerLookahead = a.proposerLookahead ∧
        b.pendingPartialWithdrawals = a.pendingPartialWithdrawals by
      have step : CapStepR config a b :=
        CapStepR.data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))
        (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2 fields.1
        (fun fwd _ held => held.transfer (.of_data (congrArg (·.data)
          (edge.validators_eq ⟨nofun, nofun, nofun⟩))) fwd
          (fun _ _ member => (edge.samePendingQueue nofun) ▸ member))
      exact ⟨step, fun _ held => held.transfer edge.registryLifecycle step.forward
        (by rw [fields.2]; exact fun _ _ => id)⟩
    constructor <;>
    simp only [EpochStage.Edge] at edge
    all_goals
    first
    | (obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
       · rfl
       · have rest := weighJustificationAndFinalization_frame weighed
         rw [← rest])
    | (split at edge
       · rw [processInactivityUpdates_frame edge]
       · exact edge ▸ rfl)
    | (split at edge
       · rw [processEth1DataReset_frame edge]
       · exact edge ▸ rfl)
    | (split at edge
       · rw [processBuilderPendingPayments_eq edge]
       · exact edge ▸ rfl)
    | (obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; rfl)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; rfl)
    | (split at edge
       · unfold processHistoricalSummariesUpdate at edge
         simp only [bind, Except.bind, pure, Except.pure] at edge
         repeat' (split at edge <;> try cases edge)
         all_goals rfl
       · unfold processHistoricalRootsUpdate at edge
         simp only [bind_ok_iff, liftAccessor_ok] at edge
         obtain ⟨_, _, edge⟩ := edge
         split at edge
         · cases edge
         split at edge
         · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
           obtain ⟨_, _, _, _, rfl⟩ := edge
           rfl
         · cases edge; rfl)
    | (split at edge
       · subst edge; rfl
       · obtain ⟨u, computed, _, _, restored⟩ :=
           processParticipationRecordUpdates_eq (state := a) (Nat.lt_of_not_le (by assumption))
         obtain rfl := Except.ok.inj (computed.symm.trans edge)
         first
         | exact congrArg (·.proposerLookahead) restored
         | exact congrArg (·.pendingPartialWithdrawals) restored)
    | (split at edge
       · unfold processSyncCommitteeUpdates at edge
         simp only [bind, Except.bind, pure, Except.pure] at edge
         repeat' (split at edge <;> try cases edge)
         all_goals rfl
       · exact edge ▸ rfl)
    | (split at edge
       · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
         obtain ⟨_, _, _, _, rfl⟩ := edge; rfl
       · exact edge ▸ rfl)

private theorem CapStep.epoch_of
    -- Two states, and a property `Q` of the stages left and a state.
    {f : Fork} {s t : BeaconState preset f}
    (Q : List EpochStage → BeaconState preset f → Prop)
    -- The property holds at the start, with all stages left.
    (start : Q EpochStage.epochStages s)
    -- Each stage from `a` to `b` carries it, given the facts from `s` to `a`.
    (each : ∀ k rest a b, EpochStage.Edge config checks k a b →
      -- These facts are a step from `s` to `a`, and the balances still match the registry.
      CapStepR config s a → (BalancesMatch s → BalancesMatch a) →
      -- And, under the conditions of the conclusion, unassigned keys keep funding and threshold.
      (s.RegistryIndexable →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance a) →
      Q (k :: rest) a → Q rest b)
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume a registry of at most `2^64` validators.
      (s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- The property holds at `t`, with no stage left.
      Q [] t := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (a.RegistryIndexable → b.RegistryIndexable) ∧
    (a.RegistryIndexable →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
      BalancesMatch a → AssignedTargets a →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b)
  have refl (a) : R a a := ⟨CapStepR.refl a, id, fun _ => id, id, fun _ _ _ _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
      fun c => two.2.2.1 c ∘ one.2.2.1 c, two.2.2.2.1 ∘ one.2.2.2.1,
      fun indexable activation aligned caps matched targets held =>
        two.2.2.2.2 (one.2.2.2.1 indexable) activation aligned caps (one.2.1 matched)
          (one.1.targets targets)
          (one.2.2.2.2 indexable activation aligned caps matched targets held)⟩
  have step k {a b : BeaconState preset f}
      (edge : EpochStage.Edge config checks k a b) : R a b := by
      refine ⟨(CapStep.epochEdge edge).1, ?_, (CapStep.epochEdge edge).2, ?_, ?_⟩
      · by_cases justification : k = .justification
        · subst k
          obtain ⟨validators, balances, _⟩ :=
            edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          simpa only [BalancesMatch, validators, balances] using (id : BalancesMatch a → _)
        · exact (EpochStage.Edge.frame edge justification).balancesMatch
      · exact edge.registryIndexable
      · intro indexable activation aligned caps matched targets held
        cases k
        case registry => exact (CapStepR.registry edge).2.1 activation held
        case rewards => exact held.rewards indexable edge
        case slashings => exact held.slashings indexable edge
        case effectiveBalances =>
          exact (CapStep.effective (config := config) edge).2.1 aligned caps held
        case pendingDeposits | pendingConsolidations =>
          simp only [EpochStage.Edge] at edge
          split at edge
          · first
            | exact (CapStep.pending edge).2.1 matched held
            | exact held.consolidations targets edge
          · cases edge; exact held
        all_goals
          obtain ⟨validators, balances, _⟩ :=
            edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          exact held.transfer (congrArg (·.data) validators)
            (fun _ _ b _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
  have whole := (processEpoch_trace ok).induction_on
    (fun rest b => R s b ∧ Q rest b) ⟨refl s, start⟩ (by
      intro k rest a b computed held
      have edge := EpochStage.action_cases.mp computed
      exact ⟨trans held.1 (step k edge),
        each k rest a b edge held.1.1 held.1.2.1 held.1.2.2.2.2 held.2⟩)
  exact ⟨whole.1.1, whole.1.2.2.1, whole.1.2.2.2.2, whole.2⟩

private theorem CapStepR.epoch
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume a registry of at most `2^64` validators.
      (s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Assume the invariant of `s`, and a current epoch below `FAR_FUTURE_EPOCH`.
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Assume the largest effective balances of the preset are whole numbers of increments.
        MaxEffectiveBalancesAligned preset →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume reached consolidation ends, funded unassigned keys and reserved scheduled keys.
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          -- Then the keys scheduled after the next epoch of `s` keep their activation reserve.
          ScheduledFree t ((getCurrentEpoch s).toNat + 1)) := by
  classical
  let Q (rest : List EpochStage) (a : BeaconState preset f) :=
    rest <:+ EpochStage.epochStages ∧ a.slot = s.slot ∧
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ a = s) ∧
    (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      MaxEffectiveBalancesAligned preset →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
      TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
        a.RegistryIndexable ∧ a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s ∧
        ScheduledFree a ((getCurrentEpoch s).toNat +
          if EpochStage.effectiveBalances ∈ rest then 0 else 1))
  have initial : Q EpochStage.epochStages s := by
    refine ⟨List.suffix_rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro valid _ _ _ _ _ _ held
    refine ⟨valid.registryIndexable,
      UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
        (UInt64.le_trans valid.settled (getPreviousEpoch_le s))), ?_⟩
    simpa [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages] using held
  have whole := CapStep.epoch_of Q initial (fun k rest a b edge previous matched funded state => by
    obtain ⟨stageSchedule, slot, first, carried⟩ := state
    have stageScheduleStep := epoch_stageSchedule_step edge first
    have slotStep := edge.slot_eq
    refine ⟨(List.suffix_cons k rest).trans stageSchedule, slotStep.trans slot,
      stageScheduleStep.1, ?_⟩
    · intro valid finite activation aligned caps targets unassigned held
      obtain ⟨indexable, checkpoint, reserve⟩ := carried valid finite activation aligned caps
        targets unassigned held
      have checkpointStep := stageScheduleStep.2 valid checkpoint
      refine ⟨edge.registryIndexable indexable, checkpointStep, ?_⟩
      by_cases before : .effectiveBalances ∈ rest
      · have input : ScheduledFree a := by
          simpa only [List.mem_cons, before, or_true, ↓reduceIte, Nat.add_zero,
            getCurrentEpoch, slot] using reserve
        have output : ScheduledFree b := by
          cases k
          case registry =>
            exact (CapStepR.registry edge).2.2.2.2 activation
              (UInt64.lt_of_le_of_lt checkpoint finite)
              (funded valid.registryIndexable activation aligned.1
                caps valid.balancesMatch targets.old unassigned) input
          case rewards =>
            exact input.rewards indexable edge
          case slashings =>
            exact input.slashings indexable edge
          case effectiveBalances =>
            simp only [EpochStage.epochStages, EpochStage.prefixStages,
              EpochStage.middleStages, EpochStage.tailStages, List.cons_append,
              List.nil_append, List.suffix_cons_iff, List.suffix_nil, List.cons.injEq,
              reduceCtorEq, false_and, false_or, true_and, or_false] at stageSchedule
            obtain rfl := stageSchedule
            simp at before
          case pendingDeposits =>
            simp only [EpochStage.Edge] at edge
            split at edge
            · exact (CapStep.pending edge).2.2.2.2 (matched valid.balancesMatch) input
            · subst b
              exact input
          case pendingConsolidations =>
            simp only [EpochStage.Edge] at edge
            split at edge
            · exact input.consolidations (previous.targetsAt True targets) edge
            · subst b
              exact input
          all_goals
            obtain ⟨validators, balances, _⟩ :=
              edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
            exact input.reframe (by simp only [getCurrentEpoch, slotStep, Nat.le_refl])
              (by simp only [getCurrentEpoch, slotStep, Nat.le_refl])
              (congrArg (·.data) validators) (congrArg (·.data) balances)
        simpa only [before, ↓reduceIte, Nat.add_zero, getCurrentEpoch, slotStep, slot] using output
      · by_cases effective : k = .effectiveBalances
        · subst k
          have input : ScheduledFree a := by
            simpa only [List.mem_cons, true_or, ↓reduceIte, Nat.add_zero, getCurrentEpoch, slot]
              using reserve
          have output := (CapStep.effective (config := config) edge).2.2.2.2 aligned.1 caps
            (input.restrict (Nat.le_succ _))
          simpa only [before, ↓reduceIte, getCurrentEpoch, slot] using output
        · have input : ScheduledFree a ((getCurrentEpoch s).toNat + 1) := by
            simpa only [List.mem_cons, eq_comm, effective, before, false_or, or_false,
              ↓reduceIte] using reserve
          have late : k ≠ .rewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧
              k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations := by
            simp only [EpochStage.epochStages, EpochStage.prefixStages,
              EpochStage.middleStages, EpochStage.tailStages, List.cons_append,
              List.nil_append, List.suffix_cons_iff, List.suffix_nil, List.cons.injEq,
              reduceCtorEq] at stageSchedule
            rcases stageSchedule with
              h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
            all_goals obtain ⟨rfl, rfl⟩ := h
            all_goals simp_all
          obtain ⟨validators, balances, _⟩ :=
            edge.records ⟨late.1, late.2.1, late.2.2.1, late.2.2.2.1,
              late.2.2.2.2, effective⟩
          have output := input.reframe (Nat.le_refl _)
            (by simp only [getCurrentEpoch, slotStep, Nat.le_refl])
            (congrArg (·.data) validators) (congrArg (·.data) balances)
          simpa only [before, ↓reduceIte] using output) ok
  exact ⟨whole.1, whole.2.1, whole.2.2.1, by
    intro valid finite activation aligned caps targets unassigned held
    exact (whole.2.2.2.2.2.2 valid finite activation aligned caps targets unassigned
      held).2.2⟩

private theorem CapStepR.slot
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- One slot, with the epoch processing if it ends an epoch, takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume a registry of at most `2^64` validators.
      (s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Assume the invariant of `s`, and a current epoch below `FAR_FUTURE_EPOCH`.
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Assume the largest effective balances of the preset are whole numbers of increments.
        MaxEffectiveBalancesAligned preset →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume reached consolidation ends, funded unassigned keys and reserved scheduled keys.
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          -- Then the keys scheduled after the current epoch of `t` keep their activation reserve.
          ScheduledFree t) := by
  have later := (runKept_advanceSlot ok).later
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cache := run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at cache advance
  have cachedInvariant := (frame_processSlot cache).invariant
  obtain ⟨boundary, advance⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases advance
  · obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.epoch advance
    have same : run.epoched.slot = s.slot := by
      obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame advance
      rw [frame.slot, processJustificationAndFinalization_slot justifiedOk]
    refine ⟨{
      capped := step.capped
      monotone := step.monotone
      forward := later
      forks := step.forks
      proposers := step.proposers
      retired := step.retired
      withdrawal := step.withdrawal
      appended := step.appended
      frozen := step.frozen
      targetsAt := ?_ }, ?_, ?_, ?_⟩
    · intro c held
      refine (step.targetsAt c held).transfer (.of_data rfl) ?_ (fun _ _ => id)
      have : getCurrentEpoch run.epoched = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, same]
      exact UInt64.le_trans (UInt64.le_of_eq this) later
    · intro c held
      refine (partials c held).transfer (.of_data rfl) ?_ (fun _ _ => id)
      have : getCurrentEpoch run.epoched = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, same]
      exact UInt64.le_trans (UInt64.le_of_eq this) later
    · intro indexable activation aligned caps matched targets held
      exact (funded indexable activation aligned caps matched targets held).transfer rfl
        (fun _ _ b _ _ read low => ⟨b, read, low⟩)
    · intro valid finite activation aligned caps targets unassigned held
      have reserve := scheduled (cachedInvariant valid) finite activation aligned caps
        targets unassigned held
      have epochs := nextSlot_epoch_of_boundary run.next_toNat boundary
      exact reserve.reframe (by simpa only [getCurrentEpoch_toNat] using Nat.le_of_eq epochs.symm)
        (by simp only [getCurrentEpoch_toNat, same]; omega) rfl rfl
  · rw [AdvanceSlotRun.result, unchanged]
    exact ⟨{
      capped := id
      monotone := fun _ v found => ⟨v, found, UInt64.le_refl _⟩
      forward := later
      forks := Nat.le_refl _
      proposers := id
      targetsAt := fun _ held => held.transfer (.of_data rfl) later (fun _ _ => id)
      retired := (CapStepR.refl (config := config) s).retired
      withdrawal := (CapStepR.refl s).withdrawal
      appended := (CapStepR.refl s).appended
      frozen := (CapStepR.refl (config := config) s).frozen },
      fun _ held => held.transfer (.of_data rfl) later (fun _ _ => id),
      fun _ _ _ _ _ _ held => held.transfer rfl
        (fun _ _ b _ _ read low => ⟨b, read, low⟩),
      fun _ _ _ _ _ _ _ held => held.transfer later rfl
        (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem CapStep.carry
    -- The state `s` is of the fork `f`, and the state `t` of the fork `h`.
    {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h}
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `t` is at or after that of `s`.
    (forks : f ≤ h)
    -- The slot of `t` is the slot of `s`.
    (slot : t.slot = s.slot := by rfl)
    -- From Fulu, the lookahead keeps proposers with assigned activation epochs.
    (proposers : AssignedProposers s → AssignedProposers t := by
      intro _
      unfold AssignedProposers
      intro fulu
      have impossible := fulu
      simp +decide at impossible)
    -- The queued consolidations keep assigned ends, reached when `c` holds.
    (targets : ∀ c, TargetsAt c s → TargetsAt c t := by
      intro c held
      unfold TargetsAt
      intro electra entry member
      first
      | (have impossible := electra; simp +decide at impossible)
      | simp [carryFields] at member) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t where
  capped capped v member := UInt64.le_trans (capped v (same ▸ member))
    (maxEffectiveBalanceAtFork_mono caps forks id)
  monotone _i v found := ⟨v, same ▸ found,
    maxEffectiveBalanceAtFork_mono caps forks id⟩
  forward := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  forks := forks
  proposers := proposers
  targetsAt := targets
  retired i v w before after _ flag _ := by
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨flag, rfl, rfl⟩
  withdrawal i v w before after := by
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨fun flag assigned => ⟨flag, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩

  appended _ j w outside found _ := by
    rw [same] at found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    omega
  frozen i v w before after _ := by
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨rfl, id⟩

private theorem CapStep.preActivation {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    (ok : queuePreActivation s electra i = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      t.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok balance
  refine ⟨?_, ?_, ?_⟩
  · have changed := CapStep.setValidator (config := config) (v := v)
      (by simpa only [getValidator, BeaconState.putBalance] using found)
      (by exact UInt64.le_refl _) (by intro _; exact UInt64.zero_le) validator
    exact {
      capped := changed.capped
      monotone := changed.monotone
      forward := changed.forward
      forks := changed.forks
      proposers := changed.proposers
      targetsAt := changed.targetsAt
      retired := changed.retired
      withdrawal := changed.withdrawal
      appended := changed.appended
      frozen := changed.frozen }
  · intro held
    obtain ⟨_, rfl⟩ := setValidator_ok validator
    intro j w located pending
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at located
    split at located
    · rename_i equal
      subst j
      cases located
      have before := getValidator_eq_ok_iff.mp found
      have unslashed := (held i.toNat v before pending).2.2
      exact ⟨⟨0, by simp [BeaconState.putValidator, BeaconState.putBalance], UInt64.le_refl _⟩,
        fun impossible => (impossible rfl).elim, unslashed⟩
    · rename_i different
      obtain ⟨⟨b, read, low⟩, eligible, unslashed⟩ := held j w located pending
      refine ⟨⟨b, ?_, low⟩, eligible, unslashed⟩
      simpa [BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, different] using read
  · obtain ⟨_, rfl⟩ := setValidator_ok validator
    rfl

/-- Queueing a waiting key leaves each assigned key, with its record and balance, as it was. -/
private theorem queuePreActivation_assigned
    -- Two Electra states and the index of a key.
    {a b : BeaconState preset .pectra}
    {index : ValidatorIndex}
    -- The key at `index` has no assigned activation epoch.
    (pending : ∀ v, a.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH)
    -- Queueing the key takes `a` to `b`.
    (ok : queuePreActivation a (by decide) index = .ok b) :
    -- The slot stays.
    b.slot = a.slot ∧
      -- The size of the registry stays.
      b.validators.data.size = a.validators.data.size ∧
      -- Each position keeps a validator with the same activation epoch.
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
          -- If that epoch is assigned, the validator and its balance stay.
          (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
            w = v ∧ b.balances.data[j]? = a.balances.data[j]?) := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok balance
  obtain ⟨inside, rfl⟩ := setValidator_ok validator
  have read : a.validators.data[index.toNat]? = some v := by
    unfold getValidator at found
    split at found <;> simp_all
  refine ⟨rfl, by simp [BeaconState.putValidator, BeaconState.putBalance], ?_⟩
  intro j old oldFound
  by_cases equal : index.toNat = j
  · subst j
    have same := Option.some.inj (oldFound.symm.trans read)
    subst old
    exact ⟨{ v with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH },
      by simp [BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set],
      rfl, fun assigned => (assigned (pending v read)).elim⟩
  · refine ⟨old, ?_, rfl, fun _ => ⟨rfl, ?_⟩⟩
    · simpa [BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, equal] using oldFound
    · simp [BeaconState.putValidator, BeaconState.putBalance, equal]

/-- Every index that the Electra upgrade queues belongs to a key with no assigned activation. -/
private theorem preActivationIndices_waiting {a : BeaconState preset .pectra}
    {index : ValidatorIndex} (member : index ∈ preActivationIndices a) :
    ∃ v, a.validators.data[index.toNat]? = some v ∧ v.activationEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨⟨v, i⟩, sorted, rfl⟩ := List.mem_map.mp member
  rw [List.mem_mergeSort] at sorted
  obtain ⟨member, waiting⟩ := List.mem_filter.mp sorted
  have found : a.validators.data[i]? = some v := by
    simpa using List.mem_zipIdx_iff_getElem?.mp member
  have small := toNat_toUInt64_of_lt (state := a) (a.validators.size_le (by decide))
    (Array.getElem?_eq_some_iff.mp found).1
  exact ⟨v, by simpa [small] using found, by simpa using waiting⟩

/-- The queued keys leave the assigned ones of the registry as they were. -/
private theorem queuePreActivation_fold_assigned
    -- Two Electra states.
    (a b : BeaconState preset .pectra)
    -- Queueing each waiting key of `a` in turn takes `a` to `b`.
    (ok : (preActivationIndices a).foldlM
      (fun s i => queuePreActivation s (by decide) i) a = .ok b) :
    -- The slot stays.
    b.slot = a.slot ∧
      -- The size of the registry stays.
      b.validators.data.size = a.validators.data.size ∧
      -- Each position keeps a validator with the same activation epoch.
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
          -- If that epoch is assigned, the validator and its balance stay.
          (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
            w = v ∧ b.balances.data[j]? = a.balances.data[j]?) := by
  refine foldlM_ok_invariant_of_mem (xs := preActivationIndices a)
    (P := fun s => s.slot = a.slot ∧ s.validators.data.size = a.validators.data.size ∧
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, s.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
          (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
            w = v ∧ s.balances.data[j]? = a.balances.data[j]?))
    ?_ ⟨rfl, rfl, fun j v found => ⟨v, found, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩ ok
  intro s x t member ⟨slot, size, kept⟩ step
  obtain ⟨va, foundA, waiting⟩ := preActivationIndices_waiting member
  obtain ⟨w, located, epoch, _⟩ := kept x.toNat va foundA
  obtain ⟨slot', size', next⟩ := queuePreActivation_assigned (a := s) (b := t) (index := x)
    (fun v found => by
      rw [located, Option.some.injEq] at found
      subst v
      exact epoch.trans waiting) step
  refine ⟨slot'.trans slot, size'.trans size, ?_⟩
  intro j v found
  obtain ⟨u, locatedU, epochU, keepU⟩ := kept j v found
  obtain ⟨z, locatedZ, epochZ, keepZ⟩ := next j u locatedU
  refine ⟨z, locatedZ, epochZ.trans epochU, fun assigned => ?_⟩
  obtain ⟨rfl, balanceU⟩ := keepU assigned
  obtain ⟨sameZ, balanceZ⟩ := keepZ (epochU ▸ assigned)
  exact ⟨sameZ, balanceZ.trans balanceU⟩

private theorem ScheduledFree.preActivation
    -- Two Electra states.
    {a b : BeaconState preset .pectra}
    -- In `a`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree a)
    -- The slot stays.
    (slot : b.slot = a.slot)
    -- The size of the registry stays.
    (size : b.validators.data.size = a.validators.data.size)
    -- Each position keeps a validator with the same activation epoch.
    (kept : ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
      ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
        -- If that epoch is assigned, the validator and its balance stay.
        (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
          w = v ∧ b.balances.data[j]? = a.balances.data[j]?)) :
    -- In `b`, each key scheduled after the current epoch keeps its activation reserve.
    ScheduledFree b := by
  intro j w located future assigned
  have outside : j < a.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp located).1
    omega
  have read : a.validators.data[j]? = some a.validators.data[j] :=
    Array.getElem?_eq_some_iff.mpr ⟨outside, rfl⟩
  obtain ⟨u, locatedU, epoch, keep⟩ := kept j _ read
  obtain rfl := Option.some.inj (located.symm.trans locatedU)
  obtain ⟨same, balances⟩ := keep (epoch ▸ assigned)
  have cur : getCurrentEpoch b = getCurrentEpoch a := by simp only [getCurrentEpoch, slot]
  have future' : (getCurrentEpoch a).toNat < a.validators.data[j].activationEpoch.toNat := by
    rw [← cur, ← epoch]
    exact future
  obtain ⟨minimum, funding, unslashed⟩ := held j _ read future' (epoch ▸ assigned)
  subst same
  refine ⟨minimum, fun distant => ?_, unslashed⟩
  obtain ⟨balance, located, low⟩ := funding (by rw [← cur]; exact distant)
  exact ⟨balance, by rw [balances]; exact located, low⟩

private theorem ScheduledFree.compoundingExcess {config : Config}
    {a b : BeaconState preset .pectra}
    {index : Nat} (held : ScheduledFree a)
    (bound : ∀ v ∈ a.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE)
    (ok : queueCompoundingExcess a (by decide) index = .ok b) :
    ScheduledFree b ∧ ∀ v ∈ b.validators.data,
      v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, excess⟩
  · exact ⟨held, bound⟩
  · exact ⟨(CapStep.excess (config := config) excess).2.2.2 held
        (fun v found _ _ => bound v (Array.mem_of_getElem? found)),
      fun w member => bound w
        (by rw [queueExcessActiveBalance_validators excess] at member; exact member)⟩

private theorem CapStepR.upgrade
    -- The state `s` comes with its fork.
    {s : ForkedBeaconState preset}
    -- The state `t` comes with a fork later than that of `s`.
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The next upgrade takes `s` to `t`.
    (ok : upgradeNext config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s.state t.val.state ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s.state → PartialsAt c t.val.state) ∧
      -- Assume the effective balance of each validator of `s` is at most its cap.
      ((∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.val.state) ∧
      -- Assume that if `t` is at Electra or later, each effective balance of `s` is within its cap.
      ((.pectra ≤ t.val.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s.state → ScheduledFree t.val.state) := by
  have frame := upgradeFrame_upgradeNext ok
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact ⟨CapStep.carry (upgradeToAltair_spec upgraded).1
      caps (by change Fork.phase0 ≤ .altair; decide) frame.slot,
      fun _ _ impossible => (by decide : ¬ Fork.pectra ≤ .altair) impossible |>.elim,
      fun _ held => held.transfer (upgradeToAltair_spec upgraded).1
        (fun _ _ b _ _ read low => ⟨b, by
          rw [(upgradeToAltair_spec upgraded).2.1]; exact read, low⟩),
      fun _ held => held.reframe
        (by
          change (getCurrentEpoch state).toNat ≤ (getCurrentEpoch _).toNat
          rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot])
        (by
          change (getCurrentEpoch state).toNat ≤ (getCurrentEpoch _).toNat
          rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot])
        (upgradeToAltair_spec upgraded).1
        (upgradeToAltair_spec upgraded).2.1⟩
  · subst ok
    exact ⟨CapStep.carry rfl caps (by change Fork.altair ≤ .bellatrix; decide),
      fun _ _ impossible => (by decide : ¬ Fork.pectra ≤ .bellatrix) impossible |>.elim,
      (fun _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · subst ok
    exact ⟨CapStep.carry rfl caps (by change Fork.bellatrix ≤ .shapella; decide),
      fun _ _ impossible => (by decide : ¬ Fork.pectra ≤ .shapella) impossible |>.elim,
      (fun _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · subst ok
    exact ⟨CapStep.carry rfl caps (by change Fork.shapella ≤ .dencun; decide),
      fun _ _ impossible => (by decide : ¬ Fork.pectra ≤ .dencun) impossible |>.elim,
      (fun _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    let R := fun (a b : BeaconState preset .pectra) => CapStepR config a b ∧
      ((∀ v ∈ a.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        ∀ v ∈ b.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) ∧
      ((∀ v ∈ a.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
      b.pendingPartialWithdrawals = a.pendingPartialWithdrawals
    have trans {a b c} (one : R a b) (two : R b c) : R a c :=
      ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
        (fun bound => two.2.2.1 (one.2.1 bound) ∘ one.2.2.1 bound),
        two.2.2.2.trans one.2.2.2⟩
    have queuedStep : R _ _ := foldlM_ok_invariant (R _)
      (fun a index b previous computed => trans previous (by
        refine ⟨(CapStep.preActivation computed).1, ?_,
          (fun _ => (CapStep.preActivation (config := config) computed).2.1),
          (CapStep.preActivation (config := config) computed).2.2⟩
        intro bound
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at computed
        obtain ⟨v, _, _, _, _, _, middle, balance, last, validator, rfl⟩ := computed
        obtain ⟨_, rfl⟩ := setBalance_ok balance
        obtain ⟨inside, rfl⟩ := setValidator_ok validator
        intro w member
        rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
        · exact bound w old
        · exact UInt64.zero_le))
      ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩ queued
    have compoundedStep : R _ _ := foldlM_ok_invariant (R _)
      (fun a index b previous computed => trans previous (by
        rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, excess⟩
        · exact ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩
        · exact ⟨(CapStep.excess excess).1,
            fun bound w member => bound w
              (by rw [queueExcessActiveBalance_validators excess] at member; exact member),
            (fun bound held => (CapStep.excess (config := config) excess).2.1 held
              (fun v found _ => bound v (Array.mem_of_getElem? found))),
            (CapStep.excess (config := config) excess).2.2.1⟩))
      ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩ compounded
    refine ⟨(CapStep.carry (s := state) (by rfl)
      caps (by decide) (by rfl)
      (by intro _ fulu; exact (by decide : ¬ Fork.fusaka ≤ .pectra) fulu |>.elim)
      (by intro _ _ electra entry member
          simp [carryFields, show ¬ Fork.pectra ≤ .dencun by decide] at member)).trans
        (queuedStep.1.trans compoundedStep.1), ?_, ?_,
        ?_⟩
    · intro _ _ electra entry member
      rw [compoundedStep.2.2.2, queuedStep.2.2.2] at member
      simp [carryFields, show ¬ Fork.pectra ≤ .dencun by decide] at member
    · intro capped held
      have bound : ∀ v ∈ state.validators.data,
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
        intro v member
        exact UInt64.le_trans (capped v member) (by
          simpa [maxEffectiveBalanceAtFork, show ¬ Fork.pectra ≤ .dencun by decide]
            using caps.activation)
      exact compoundedStep.2.2.1 (queuedStep.2.1 bound)
        (queuedStep.2.2.1 bound (held.transfer rfl
          (fun _ _ b _ _ read low => ⟨b, read, low⟩)))
    · intro cappedAll held
      have capped := cappedAll (show Fork.pectra ≤ .pectra by decide)
      have bound : ∀ v ∈ state.validators.data,
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
        intro v member
        exact UInt64.le_trans (capped v member) (by
          simpa [maxEffectiveBalanceAtFork, show ¬ Fork.pectra ≤ .dencun by decide]
            using caps.activation)
      have kept := queuePreActivation_fold_assigned _ _ queued
      have waiting := ScheduledFree.preActivation
        (held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl) kept.1 kept.2.1 kept.2.2
      exact (foldlM_ok_invariant (fun b => ScheduledFree b ∧
        ∀ v ∈ b.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE)
        (fun _ _ _ previous computed =>
          ScheduledFree.compoundingExcess (config := config) previous.1 previous.2
            computed)
        ⟨waiting, queuedStep.2.1 bound⟩ compounded).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    refine ⟨CapStep.carry (upgradeToFulu_spec upgraded).1
      caps (by change Fork.pectra ≤ .fusaka; decide) frame.slot
      (fun _ => ?_) (fun _ held => ?_), ?_, fun _ held =>
        held.transfer (upgradeToFulu_spec upgraded).1
          (fun _ _ b _ _ read low => ⟨b, by
            rw [(upgradeToFulu_spec upgraded).2.1]; exact read, low⟩),
        fun _ held => held.transfer
          (by rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
              exact UInt64.le_refl _)
          (upgradeToFulu_spec upgraded).1
          (fun _ _ b _ _ _ read low => ⟨b, by
            rw [(upgradeToFulu_spec upgraded).2.1]; exact read, low⟩)⟩
    · obtain ⟨lookahead, initialized, final⟩ := bind_ok_iff.mp upgraded
      cases final
      intro _ i member
      exact initializeProposerLookahead_assigned (liftAccessor_ok.mp initialized) i member
    · obtain ⟨lookahead, initialized, final⟩ := bind_ok_iff.mp upgraded
      cases final
      intro electra entry member index named
      obtain ⟨v, found, assigned, active⟩ :=
        held (show Fork.pectra ≤ .pectra by decide) entry
          (by simpa [carryFields, carryList] using member) index named
      refine ⟨v, by simpa [carryFields, carryRooted] using found, assigned,
        fun reach => UInt64.le_trans (active reach) ?_⟩
      rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
      exact UInt64.le_refl _
    · intro c held electra entry member
      obtain ⟨lookahead, initialized, final⟩ := bind_ok_iff.mp upgraded
      cases final
      obtain ⟨v, found, assigned, active⟩ :=
        held (show Fork.pectra ≤ .pectra by decide) entry
          (by simpa [carryFields, carryList] using member)
      refine ⟨v, by simpa [carryFields, carryRooted] using found, assigned,
        fun reach => UInt64.le_trans (active reach) ?_⟩
      rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
      exact UInt64.le_refl _
  · obtain ⟨after, upgraded, rfl⟩ := ok
    obtain ⟨same, balances, -⟩ := upgradeToGloas_spec upgraded
    obtain ⟨-, queue, -⟩ := upgradeToGloas_kept upgraded
    have cache := upgradeToGloas_proposerLookahead upgraded
    have partials := upgradeToGloas_pendingPartialWithdrawals upgraded
    have forward : getCurrentEpoch state ≤ getCurrentEpoch after := by
      rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
      exact UInt64.le_refl _
    refine ⟨CapStep.carry same caps (by change Fork.fusaka ≤ .glamsterdam; decide) frame.slot
      (fun held => held.transfer (.of_data same)
        fun _ => ⟨by change Fork.fusaka ≤ .fusaka; decide, cache⟩)
      (fun c held electra entry member index named => ?_), fun c held electra entry member => ?_,
      fun _ held => held.transfer same (fun _ _ b _ _ read low => ⟨b, by rw [balances]; exact read,
        low⟩),
      fun _ held => held.transfer forward same (fun _ _ b _ _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩)⟩
    · have before : entry ∈ (state.pendingConsolidations (by decide)).data.toList := by
        rw [← queue]; exact member
      obtain ⟨v, found, assigned, active⟩ := held
        (show Fork.pectra ≤ Fork.fusaka by decide) entry before
        index named
      exact ⟨v, by rw [same]; exact found, assigned,
        fun reach => UInt64.le_trans (active reach) forward⟩
    · have before : entry ∈ (state.pendingPartialWithdrawals (by decide)).data.toList := by
        rw [← partials]; exact member
      obtain ⟨v, found, assigned, active⟩ := held
        (show Fork.pectra ≤ Fork.fusaka by decide) entry before
      exact ⟨v, by rw [same]; exact found, assigned,
        fun reach => UInt64.le_trans (active reach) forward⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨same, balances, -, -, -, -, partials, queue, -⟩ := upgradeHezeFields_lists
      (config := config) state
    have forward : getCurrentEpoch state ≤ getCurrentEpoch (upgradeHezeFields config state) := by
      rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
      exact UInt64.le_refl _
    refine ⟨CapStep.carry same caps (by change Fork.glamsterdam ≤ .hegota; decide) frame.slot
      (fun held => held.transfer (.of_data same)
        fun _ => ⟨by change Fork.fusaka ≤ .glamsterdam; decide, rfl⟩)
      (fun c held electra entry member index named => ?_), fun c held electra entry member => ?_,
      fun _ held => held.transfer same (fun _ _ b _ _ read low => ⟨b, by rw [balances]; exact read,
        low⟩),
      fun _ held => held.transfer forward same (fun _ _ b _ _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩)⟩
    · have before : entry ∈ (state.pendingConsolidations (by decide)).data.toList := by
        rw [← queue]; exact member
      obtain ⟨v, found, assigned, active⟩ := held
        (show Fork.pectra ≤ Fork.glamsterdam by decide) entry before
        index named
      exact ⟨v, by rw [same]; exact found, assigned,
        fun reach => UInt64.le_trans (active reach) forward⟩
    · have before : entry ∈ (state.pendingPartialWithdrawals (by decide)).data.toList := by
        rw [← partials]; exact member
      obtain ⟨v, found, assigned, active⟩ := held
        (show Fork.pectra ≤ Fork.glamsterdam by decide) entry before
      exact ⟨v, by rw [same]; exact found, assigned,
        fun reach => UInt64.le_trans (active reach) forward⟩

private theorem preKeyCharge_upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t)
    (electra : .pectra ≤ s.fork)
    (candidate : Nat → Bool) :
    ∀ i, preKeyCharge candidate t.val.state i = preKeyCharge candidate s.state i := by
  obtain ⟨fork, state⟩ := s
  cases fork <;> simp +decide at electra
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, balances, _⟩ := upgradeToFulu_spec upgraded
    intro i
    simp only [preKeyCharge, validators, balances, maxEffectiveBalanceAtFork,
      show Fork.pectra ≤ .pectra from by decide,
      show Fork.pectra ≤ .fusaka from by decide]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, balances, _⟩ := upgradeToGloas_spec upgraded
    intro i
    simp only [preKeyCharge, validators, balances, maxEffectiveBalanceAtFork,
      show Fork.pectra ≤ .fusaka from by decide,
      show Fork.pectra ≤ .glamsterdam from by decide]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, balances, _⟩ := upgradeHezeFields_lists (config := config) state
    intro i
    simp only [preKeyCharge, validators, balances, maxEffectiveBalanceAtFork,
      show Fork.pectra ≤ .glamsterdam from by decide,
      show Fork.pectra ≤ .hegota from by decide]

private theorem CapStep.upgrades
    -- Two states, possibly at two different forks.
    {s t : ForkedBeaconState preset}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The upgrades due at the slot of `s` take it to `t`.
    (ok : processUpgrades config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s.state t.state ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      -- Assume the effective balance of each validator of `s` is at most its cap.
      ((∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.state) ∧
      -- If `s` is at Electra or later, the charge of each position stays.
      (.pectra ≤ s.fork → ∀ candidate i,
        preKeyCharge candidate t.state i = preKeyCharge candidate s.state i) ∧
      -- Assume that if `t` is at Electra or later, each effective balance of `s` is within its cap.
      ((.pectra ≤ t.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s.state → ScheduledFree t.state) := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨first, partials, funded, scheduled⟩ := CapStepR.upgrade caps nextOk
    obtain ⟨last, assigned, retained, charge, reserve⟩ := ih next rest
    exact ⟨first.trans last,
      (fun c => assigned c ∘ partials c),
      (fun capped => retained (first.capped capped) ∘ funded capped),
      fun electra candidate i =>
        (charge (Nat.le_trans electra first.forks) candidate i).trans
          (preKeyCharge_upgrade nextOk electra candidate i),
      fun capped => reserve
          (fun reached => first.capped (capped reached)) ∘
        scheduled (fun reached => capped (Nat.le_trans reached last.forks))⟩
  | case2 s notDue =>
    cases ok
    exact ⟨CapStepR.refl _, fun _ => id, (fun _ => id), (fun _ _ _ => rfl), fun _ => id⟩

private theorem CapStep.step {s t : ForkedBeaconState preset}
    (step : Step config checks s t)
    (caps : CapOrder preset) :
    CapStepR config s.state t.state ∧ (∀ c, PartialsAt c s.state → PartialsAt c t.state) := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have block := CapStepR.block caps.compounding blockRun.processedOk
    exact ⟨block.1, block.2.1⟩
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨first, partials, _⟩ := CapStepR.slot slotOk
    obtain ⟨last, assigned, _⟩ := CapStep.upgrades caps upgrades
    exact ⟨first.trans last, fun c => assigned c ∘ partials c⟩

/-- Each step of a run is a cap step, at every fork, and keeps the queued partials assigned. -/
private theorem CapStepR.run_all {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (caps : CapOrder preset) :
    CapStepR config s.state t.state ∧ (∀ c, PartialsAt c s.state → PartialsAt c t.state) := by
  induction run with
  | nil => exact ⟨CapStepR.refl _, fun _ => id⟩
  | snoc pre step ih =>
    obtain ⟨last, partials⟩ := CapStep.step step caps
    exact ⟨ih.1.trans last, fun c => partials c ∘ ih.2 c⟩

/-- A validator's largest effective balance at a fork is at least that before Electra. -/
theorem minimum_cap
    (caps : CapOrder preset)
    {h : Fork} (v : Validator) :
    preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v := by
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
  split
  · split
    · exact UInt64.le_trans caps.activation caps.compounding
    · exact caps.activation
  · exact UInt64.le_refl _

private theorem genesis_assigned_queues {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    AssignedPartials g.state ∧ AssignedTargets g.state ∧ AssignedProposers g.state := by
  have before := genesis.before
  refine ⟨?_, ?_, ?_⟩ <;> intro fork
  all_goals exact (Nat.not_le_of_lt before (Nat.le_trans (by decide) fork)).elim

private theorem genesis_reached_queues {g : ForkedBeaconState preset} (reached : Prop)
    (genesis : Genesis (config := config) (checks := checks) g) :
    PartialsAt reached g.state ∧ TargetsAt reached g.state := by
  have before := genesis.before
  refine ⟨?_, ?_⟩ <;> intro fork
  all_goals exact (Nat.not_le_of_lt before (Nat.le_trans (by decide) fork)).elim

private theorem CapStep.run_of
    -- Three states, and a run from `s` to `t`.
    {g s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    -- A run from `g` to `s`.
    (shared : Run config checks g s)
    -- The caps of the preset are in order, and a bound on the forks.
    (caps : CapOrder preset) (bound : Fork)
    -- From `g` to `s`, the facts of every validator hold, with the queued partial withdrawals.
    (base : CapStepR config g.state s.state ∧
      (∀ c, PartialsAt c g.state → PartialsAt c s.state) ∧
      -- The invariant is carried from `g` to `s`.
      (Invariant g.state → Invariant s.state) ∧
      -- Assume `g` is a genesis state, and the largest effective balances are aligned.
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        -- If the current epoch of `s` is not far future, its unassigned keys keep funding.
        getCurrentEpoch s.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance s.state))
    -- A property `Q` of the runs from `s`, which holds for the empty run.
    (Q : ∀ {a}, Run config checks s a → Prop) (initial : Q .nil)
    -- A step to a fork within the bound carries `Q`, given the same facts from `g` to its start.
    (next : ∀ {a b}, (pre : Run config checks s a) → (step : Step config checks a b) →
      b.fork ≤ bound → CapStepR config g.state a.state →
      (∀ c, PartialsAt c g.state → PartialsAt c a.state) →
      (Invariant g.state → Invariant a.state) →
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch a.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance a.state) →
      Q pre → Q (pre.snoc step))
    -- The fork of `t` is within the bound.
    (within : t.fork ≤ bound) :
    -- From `g` to `t`, the facts of every validator hold, with the queued partial withdrawals.
    (CapStepR config g.state t.state ∧ (∀ c, PartialsAt c g.state → PartialsAt c t.state) ∧
      -- The invariant is carried from `g` to `t`.
      (Invariant g.state → Invariant t.state) ∧
      -- Assume `g` is a genesis state, and the largest effective balances are aligned.
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        -- If the current epoch of `t` is not far future, its unassigned keys keep funding.
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state)) ∧
      -- The property holds for the run from `s` to `t`.
      Q run := by
  induction run with
  | nil => exact ⟨base, initial⟩
  | snoc pre step ih =>
    obtain ⟨⟨first, assigned, invariant, funded⟩, carried⟩ :=
      ih (Nat.le_trans step.chainStep.fork_le within)
    refine ⟨?_, next pre step within first assigned invariant funded carried⟩
    obtain ⟨last, partials⟩ := CapStep.step step caps
    refine ⟨first.trans last, fun c => partials c ∘ assigned c, ?_, ?_⟩
    · intro held
      cases step with
      | block _ _ _ ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact (frame_processBlock blockRun.processedOk).invariant
          (invariant held)
      | slot ok => exact (advanceSlotAcross_invariant (invariant held) ok).1
    · intro genesis aligned finite
      have finiteBefore := UInt64.lt_of_le_of_lt last.forward finite
      have held := funded genesis aligned finiteBefore
      have genesisWitness := genesis
      obtain ⟨_, _, _, _, initialized⟩ := genesisWitness
      obtain ⟨initialPartials, initialTargets, _⟩ := genesis_assigned_queues genesis
      have valid := invariant genesis.invariant
      have capped := first.capped genesis.effectiveBalance_capped
      have targets := first.targets initialTargets
      have assigned := (assigned False initialPartials.at).old
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact (CapStepR.block caps.compounding blockRun.processedOk).2.2.1
          ((shared.append pre).activationExitOrder genesis) valid.exitsOrdered assigned
          finiteBefore capped
          valid.balancesMatch
          (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
            (shared.append pre).chainSteps).2
          (fun altair => ((shared.append pre).syncCommittee_activation_assigned genesis altair).1)
          held
      | slot ok =>
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        obtain ⟨slotStep, _, slotFunded, _⟩ := CapStepR.slot slotOk
        obtain ⟨upStep, _, upFunded, _⟩ := CapStep.upgrades caps upgrades
        exact upFunded (slotStep.capped capped)
          (slotFunded valid.registryIndexable caps.activation aligned.1
            (minimum_cap caps) valid.balancesMatch targets held)

private theorem CapStepR.run {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (caps : CapOrder preset) :
    CapStepR config s.state t.state ∧ (∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      (Invariant s.state → Invariant t.state) ∧
      (Genesis (config := config) (checks := checks) s → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  (CapStep.run_of run .nil caps t.fork
    ⟨CapStepR.refl _, fun _ => id, id,
      fun genesis _ _ => genesis_unassigned_eligible_balance genesis⟩
    (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ _ => trivial) (Nat.le_refl _)).1

private theorem genesis_scheduled_reserve {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    ScheduledFree g.state := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  intro i v found future assigned
  have classified := initializeBeaconStateFromEth1_activation_epochs initialized v
    (Array.mem_of_getElem? found)
  rcases classified with unassigned | first
  · exact False.elim (assigned unassigned)
  · simp only [first, GENESIS_EPOCH, UInt64.toNat_zero] at future
    omega

private theorem run_scheduled_walk {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state ∧ ScheduledFree x.state := by
  let Q := fun {a} (_ : Run config checks g a) =>
    getCurrentEpoch a.state < FAR_FUTURE_EPOCH → ScheduledFree a.state
  have whole := CapStep.run_of run .nil caps x.fork
    ⟨CapStepR.refl _, fun _ => id, id, fun h _ _ => genesis_unassigned_eligible_balance h⟩
    Q (fun _ => genesis_scheduled_reserve genesis)
    (fun {a b} pre step _ first assigned invariant funded held => by
      intro finiteB
      have last := (CapStep.step step caps).1
      have finiteA := UInt64.lt_of_le_of_lt last.forward finiteB
      have valid := invariant genesis.invariant
      have capped := first.capped genesis.effectiveBalance_capped
      obtain ⟨partials, targets⟩ := genesis_reached_queues True genesis
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact (CapStepR.block caps.compounding blockRun.processedOk).2.2.2.2
          (pre.activationExitOrder genesis) valid.exitsOrdered (assigned True partials)
          capped valid.balancesMatch
          (by obtain ⟨_, _, _, _, initialized⟩ := genesis
              exact (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
                pre.chainSteps).2)
          (fun altair => (pre.syncCommittee_activation_bounded genesis altair).1)
          (held finiteA)
      | slot ok =>
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        have slot := CapStepR.slot slotOk
        have upgrade := CapStep.upgrades caps upgrades
        exact upgrade.2.2.2.2 (fun _ => slot.1.capped capped)
          (slot.2.2.2 valid finiteA caps.activation aligned
            (minimum_cap caps)
            (first.targetsAt True targets)
            (funded genesis aligned finiteA) (held finiteA))) (Nat.le_refl _)
  exact ⟨whole.1.2.2.2 genesis aligned finite, whole.2 finite⟩

theorem run_scheduled_reserve {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    ScheduledEligibleBalance x.state :=
  fun _ => (run_scheduled_walk run genesis caps aligned finite).2

/-- A key without an activation epoch keeps its effective balance funded.

From Electra, the eligible keys that are not yet active also keep their activation reserve. -/
theorem run_eligible_balance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state ∧ ScheduledEligibleBalanceElectra x.state := by
  obtain ⟨unassigned, scheduled⟩ :=
    run_scheduled_walk run genesis caps aligned finite
  refine ⟨unassigned, fun _ i v found guard future => ?_⟩
  by_cases far : v.activationEpoch = FAR_FUTURE_EPOCH
  · obtain ⟨⟨b, read, low⟩, minimum, unslashed⟩ := unassigned i v found far
    exact ⟨fun _ => ⟨b, read, low⟩, minimum (guard.resolve_left (not_not.mpr far)), unslashed⟩
  · obtain ⟨minimum, funding, unslashed⟩ :=
      scheduled i v found (UInt64.lt_iff_toNat_lt.mp future) far
    exact ⟨funding, minimum, unslashed⟩

theorem run_unassigned_eligible_balance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state :=
  (run_eligible_balance run genesis caps aligned finite).1

private theorem preKeyCharge_assigned {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (lifecycle : RegistryLifecycle s t)
    (candidate : Nat → Bool) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    preKeyCharge candidate t i = preKeyCharge candidate s i := by
  obtain ⟨w, read, kept⟩ := lifecycle.validators i v found
  have later : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [kept.activationEpoch assigned]
    exact assigned
  simp only [preKeyCharge, found, read, Option.map_some, assigned, later,
    ↓reduceIte, Option.getD_some]

private theorem preKeyCharge_pending
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and `candidate` selects the positions whose charge counts.
    {electra : .pectra ≤ f} (candidate : Nat → Bool)
    -- The pending deposits take `s` to `t`.
    (ok : processPendingDeposits config checks s electra = .ok t)
    -- The balances of `s` match its registry.
    (matched : BalancesMatch s)
    -- Each validator of `s` activates at or before its exit epoch.
    (activation : ActivationExitOrder s)
    -- Each validator of `s` exits at or before its withdrawable epoch.
    (exits : ExitsOrdered s)
    -- The current epoch of `s` is below `FAR_FUTURE_EPOCH`.
    (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    -- The number `budget` bounds the growth below.
    (budget : Nat)
    -- The sum adds the balance growth of each key not withdrawable at the current epoch of `s`.
    (funded : (∑ i ∈ Finset.range t.validators.data.size,
      if (s.validators.data[i]?.map (fun v =>
        decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else ((t.balances.data[i]?.map UInt64.toNat).getD 0) -
        ((s.balances.data[i]?.map UInt64.toNat).getD 0)) +
      -- That sum plus the deposit balance to consume of `t` is at most the budget.
      (t.depositBalanceToConsume electra).toNat ≤ budget) :
    -- The charges of `t` and its deposit balance to consume are at most those of `s` plus `budget`.
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) + budget := by
  have growth := (CapStep.pending (config := config) ok).2.2.2.1 matched candidate
  have each (i : Nat) : preKeyCharge candidate t i ≤ preKeyCharge candidate s i +
      if (s.validators.data[i]?.map (fun v =>
        decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else ((t.balances.data[i]?.map UInt64.toNat).getD 0) -
        ((s.balances.data[i]?.map UInt64.toNat).getD 0) := by
    split
    · rename_i withdrawn
      cases found : s.validators.data[i]? with
      | none => simp [found] at withdrawn
      | some v =>
        have member := Array.mem_of_getElem? found
        have first := UInt64.le_iff_toNat_le.mp (activation v member)
        have second := UInt64.le_iff_toNat_le.mp (exits v member)
        have last := UInt64.lt_iff_toNat_lt.mp finite
        have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
          simp only [found, Option.map_some, Option.getD_some, decide_eq_true_eq] at withdrawn
          intro far
          rw [far] at first
          omega
        rw [preKeyCharge_assigned (registryLifecycle_processPendingDeposits ok)
          candidate found assigned]
        omega
    · exact growth i
  have sums := Finset.sum_le_sum (s := Finset.range t.validators.data.size)
    (fun i _ => each i)
  rw [Finset.sum_add_distrib] at sums
  rw [preKeyCharge_sum_range candidate s (registryLifecycle_processPendingDeposits ok).size_le]
    at sums
  omega

private theorem preKeyCharge_epoch
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later.
    (electra : .pectra ≤ f)
    -- `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
    (minimum : ∀ {h : Fork} (v : Validator),
      preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v)
    -- The invariant of the transition holds for `s`.
    (valid : Invariant s)
    -- Each validator of `s` activates at or before its exit epoch.
    (ordered : ActivationExitOrder s)
    -- From Electra, both ends of each queued consolidation of `s` have assigned activation epochs.
    (targets : AssignedTargets s)
    -- The unassigned validators of `s` keep their funding and threshold, and none is slashed.
    (held : UnassignedEligibleBalance s)
    -- The current epoch of `s` is below `FAR_FUTURE_EPOCH`.
    (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    -- The function `candidate` selects the positions whose charge counts.
    (candidate : Nat → Bool)
    -- The number `cap` bounds the growth of one epoch.
    (cap : Nat)
    -- With matched balances, pending deposits add at most `cap` to growth and amount to consume.
    (pendingLaw : ∀ (a b : BeaconState preset f),
      processPendingDeposits config checks a electra = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume electra).toNat ≤
          (a.depositBalanceToConsume electra).toNat + cap)
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The charges plus the deposit balance to consume grow by at most `cap`.
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
          (s.depositBalanceToConsume electra).toNat + cap := by
  let pendingStage : EpochStage → Bool := fun k =>
    match k with | .pendingDeposits => true | _ => false
  let total (a : BeaconState preset f) :=
    (∑ i ∈ Finset.range a.validators.data.size, preKeyCharge candidate a i) +
      (a.depositBalanceToConsume electra).toNat
  let Q (rest : List EpochStage) (a : BeaconState preset f) :=
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ a = s) ∧
      a.slot = s.slot ∧
      ActivationExitOrder a ∧ ExitsOrdered a ∧ a.RegistryIndexable ∧
      a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s ∧
      total a + cap * rest.countP pendingStage ≤ total s + cap
  have finalized : s.finalizedCheckpoint.epoch ≤ getCurrentEpoch s :=
    UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
      (UInt64.le_trans valid.settled (getPreviousEpoch_le s)))
  have start : Q EpochStage.epochStages s := by
    refine ⟨fun _ => ⟨rfl, rfl⟩, rfl, ordered, valid.exitsOrdered, valid.registryIndexable,
      finalized, ?_⟩
    simp [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
      EpochStage.tailStages, pendingStage]
  have whole := CapStep.epoch_of Q start (fun k rest a b edge previous matched funded state => by
    obtain ⟨first, slot, activationOrder, exits, indexable, checkpoint, budget⟩ := state
    have finiteA : getCurrentEpoch a < FAR_FUTURE_EPOCH := by
      simpa only [getCurrentEpoch, slot] using finite
    have stageScheduleStep := epoch_stageSchedule_step edge first
    refine ⟨stageScheduleStep.1, edge.slot_eq.trans slot, edge.activationExitOrder activationOrder,
      ?_, edge.registryIndexable indexable, stageScheduleStep.2 valid checkpoint, ?_⟩
    · by_cases justification : k = .justification
      · subst k
        obtain ⟨validators, _, _⟩ := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
        simpa only [ExitsOrdered, validators] using exits
      · exact (EpochStage.Edge.frame edge justification).exitsOrdered exits
    · by_cases pending : k = .pendingDeposits
      · subst k
        have processed : processPendingDeposits config checks a electra = .ok b := by
          simpa only [EpochStage.Edge, electra, ↓reduceDIte] using edge
        have paid := preKeyCharge_pending candidate processed (matched valid.balancesMatch)
          activationOrder exits finiteA _ (pendingLaw a b processed (matched valid.balancesMatch))
        have count : (EpochStage.pendingDeposits :: rest).countP pendingStage =
            rest.countP pendingStage + 1 := by
          simp only [List.countP_cons, pendingStage, ↓reduceIte]
        rw [count] at budget
        rw [Nat.mul_add, Nat.mul_one] at budget
        change total b + cap * rest.countP pendingStage ≤ total s + cap
        have paid' : total b ≤ total a + cap := by
          simpa only [total, Nat.add_assoc] using paid
        omega
      · have keywise := preKeyCharge_epochEdge edge pending electra indexable activation
          (funded valid.registryIndexable activation aligned.1 minimum valid.balancesMatch
            targets held)
          (previous.targets targets) (UInt64.lt_of_le_of_lt checkpoint finite)
          candidate
        have summed := Finset.sum_le_sum (s := Finset.range b.validators.data.size)
          (fun i _ => keywise i)
        rw [preKeyCharge_sum_range candidate a edge.registryLifecycle.size_le] at summed
        have carry := edge.depositCarry pending
        have absent : pendingStage k = false := by cases k <;> simp_all [pendingStage]
        simp only [List.countP_cons, absent, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero] at budget
        change total b + cap * rest.countP pendingStage ≤ total s + cap
        dsimp only [total] at budget ⊢
        rw [carry]
        omega) ok
  simpa only [total, List.countP_nil, Nat.mul_zero, Nat.add_zero]
    using whole.2.2.2.2.2.2.2.2.2

private theorem preKeyCharge_slot
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later.
    (electra : .pectra ≤ f)
    -- The function `candidate` selects the positions whose charge counts.
    (candidate : Nat → Bool)
    -- The number `cap` bounds the growth of one epoch.
    (cap : Nat)
    -- After the slot is cached, the epoch processing grows the charges by at most `cap`.
    (epochBound : ∀ (a b : BeaconState preset f),
      processSlot s = .ok a →
      getCurrentEpoch s < FAR_FUTURE_EPOCH →
      a.validators = s.validators → a.balances = s.balances →
      a.slot = s.slot → a.depositBalanceToConsume = s.depositBalanceToConsume →
      processEpoch config checks a = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
            (s.depositBalanceToConsume electra).toNat + cap)
    -- One slot takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) :
    -- The charges plus the deposit balance to consume grow by at most `cap` per epoch crossed.
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
          (s.depositBalanceToConsume electra).toNat +
            cap * ((getCurrentEpoch t).toNat - (getCurrentEpoch s).toNat) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have slot := (frame_processSlot run.cachedOk).slot
  have sum := run.next_toNat
  have fields : run.cached.validators = s.validators ∧ run.cached.balances = s.balances ∧
      run.cached.depositBalanceToConsume = s.depositBalanceToConsume := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have epoch := nextSlot_epoch_of_boundary sum boundary
    have finite : getCurrentEpoch s < FAR_FUTURE_EPOCH := by
      have limit := run.next.toNat_lt
      have lower := getCurrentEpoch_toNat_le_slot s
      apply UInt64.lt_iff_toNat_lt.mpr
      change (getCurrentEpoch s).toNat < 18446744073709551615
      omega
    have paid := epochBound run.cached run.epoched run.cachedOk finite fields.1 fields.2.1 slot
      fields.2.2 epochedOk
    have difference : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat -
        s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = 1 := by omega
    simpa only [preKeyCharge, getCurrentEpoch_toNat, difference, Nat.mul_one] using paid
  · rw [AdvanceSlotRun.result, same]
    have epoch := nextSlot_epoch_of_inside sum inside
    have difference : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat -
        s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = 0 := by omega
    simp only [preKeyCharge, getCurrentEpoch_toNat, difference, Nat.mul_zero,
      Nat.add_zero, fields.1, fields.2.1, fields.2.2, Nat.le_refl]

private theorem preKeyCharge_upgrades
    -- Two states, possibly at two different forks.
    {s t : ForkedBeaconState preset}
    -- The fork of `s` is Electra or later.
    (electra : .pectra ≤ s.fork)
    -- The candidates.
    (candidate : Nat → Bool)
    -- The charge of each position stays.
    (charge : ∀ i, preKeyCharge candidate t.state i = preKeyCharge candidate s.state i)
    -- The upgrades due at the slot of `s` take it to `t`.
    (ok : processUpgrades config checks s = .ok t) :
    -- The charges plus the deposit balance to consume stay.
    (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i) +
      (t.state.depositBalanceToConsume (Nat.le_trans electra
        (processUpgrades_fork_le ok))).toNat =
        (∑ i ∈ Finset.range s.state.validators.data.size, preKeyCharge candidate s.state i) +
          (s.state.depositBalanceToConsume electra).toNat := by
  have total :
      (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i) =
        ∑ i ∈ Finset.range s.state.validators.data.size, preKeyCharge candidate s.state i := by
    rw [← preKeyCharge_sum_range candidate t.state
      (Nat.le_max_right s.state.validators.data.size t.state.validators.data.size),
      ← preKeyCharge_sum_range candidate s.state (Nat.le_max_left _ _)]
    exact Finset.sum_congr rfl (fun i _ => charge i)
  have carry := depositCarry_processUpgrades ok
  have later : .pectra ≤ t.fork := Nat.le_trans electra (processUpgrades_fork_le ok)
  simp only [electra, later, ↓reduceDIte] at carry
  rw [total, carry]

private theorem preKeyCharge_step
    -- Two states, possibly at two different forks.
    {s t : ForkedBeaconState preset}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `s` is Electra or later.
    (electra : .pectra ≤ s.fork)
    -- The candidates, and the cap of the growth of one epoch.
    (candidate : Nat → Bool) (cap : Nat)
    -- A block on `s` does not raise the charges plus the deposit balance to consume.
    (blocks : ∀ (engine : ExecutionEngine preset s.fork)
      (block : BeaconBlock preset s.fork) (b : BeaconState preset s.fork),
      processBlock config checks engine s.state block = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.state.validators.data.size,
            preKeyCharge candidate s.state i) + (s.state.depositBalanceToConsume electra).toNat)
    -- After the slot of `s` is cached, the epoch processing raises them by at most `cap`.
    (epochs : ∀ (a b : BeaconState preset s.fork),
      processSlot s.state = .ok a →
      getCurrentEpoch s.state < FAR_FUTURE_EPOCH →
      a.validators = s.state.validators → a.balances = s.state.balances →
      a.slot = s.state.slot → a.depositBalanceToConsume = s.state.depositBalanceToConsume →
      processEpoch config checks a = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.state.validators.data.size,
            preKeyCharge candidate s.state i) +
            (s.state.depositBalanceToConsume electra).toNat + cap)
    -- One step of a run takes `s` to `t`.
    (step : Step config checks s t) :
    -- The charges plus the deposit balance to consume grow by at most `cap` per epoch crossed.
    (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i) +
      (if h : .pectra ≤ t.fork then (t.state.depositBalanceToConsume h).toNat else 0) ≤
        (∑ i ∈ Finset.range s.state.validators.data.size, preKeyCharge candidate s.state i) +
          (s.state.depositBalanceToConsume electra).toNat +
            cap * ((getCurrentEpoch t.state).toNat - (getCurrentEpoch s.state).toNat) := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have bound := blocks engine signed.message _ run.processedOk
    have slot := (frame_processBlock run.processedOk).slot
    simpa only [electra, ↓reduceDIte, getCurrentEpoch, slot, Nat.sub_self, Nat.mul_zero,
      Nat.add_zero] using bound
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have bound := preKeyCharge_slot electra candidate cap epochs slotOk
    have up := CapStep.upgrades caps upgrades
    have unchanged := preKeyCharge_upgrades (s := ⟨s.fork, advanced⟩) electra candidate
      (up.2.2.2.1 electra candidate) upgrades
    have slot := processUpgrades_slot upgrades
    have later : Fork.pectra ≤ t.fork :=
      Nat.le_trans electra (processUpgrades_fork_le (forked := ⟨s.fork, advanced⟩) upgrades)
    simp only [later, ↓reduceDIte]
    rw [unchanged]
    simpa only [getCurrentEpoch, slot] using bound

theorem preKeyCharge_run
    -- A run from `g` to `x`.
    {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x)
    -- The run starts at a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run from `x` to `u`.
    (head : Run config checks x u)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The candidates, and the cap of the growth of one epoch.
    (candidate : Nat → Bool) (cap : Nat)
    -- Up to the fork of `u`, pending deposits from matched balances add at most `cap` in all.
    (pendingLaw : ∀ {f : Fork} (a b : BeaconState preset f) (e : .pectra ≤ f),
      f ≤ u.fork → processPendingDeposits config checks a e = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume e).toNat ≤ (a.depositBalanceToConsume e).toNat + cap)
    -- Up to the fork of `u`, a block keeps the deposit balance to consume.
    (blockLaw : ∀ {f : Fork} (a b : BeaconState preset f)
      (engine : ExecutionEngine preset f) (block : BeaconBlock preset f),
      f ≤ u.fork → processBlock config checks engine a block = .ok b →
      b.depositBalanceToConsume = a.depositBalanceToConsume) :
    -- The charges plus the deposit balance to consume grow by at most `cap` per epoch crossed.
    (∑ i ∈ Finset.range u.state.validators.data.size, preKeyCharge candidate u.state i) +
      (if h : .pectra ≤ u.fork then (u.state.depositBalanceToConsume h).toNat else 0) ≤
        (∑ i ∈ Finset.range x.state.validators.data.size, preKeyCharge candidate x.state i) +
          (x.state.depositBalanceToConsume electra).toNat +
            cap * ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) := by
  let total (a : ForkedBeaconState preset) :=
    (∑ i ∈ Finset.range a.state.validators.data.size, preKeyCharge candidate a.state i) +
      (if h : .pectra ≤ a.fork then (a.state.depositBalanceToConsume h).toNat else 0)
  let Q := fun {a : ForkedBeaconState preset} (_ : Run config checks x a) =>
    .pectra ≤ a.fork ∧ getCurrentEpoch x.state ≤ getCurrentEpoch a.state ∧
      total a ≤ total x + cap *
        ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat)
  have result := CapStep.run_of head shared caps u.fork
    (CapStepR.run shared caps) Q
    ⟨electra, UInt64.le_refl _, by simp [total]⟩
    (fun {a b} pre step within first partials invariant funded previous => by
      have last := (CapStep.step step caps).1
      refine ⟨Nat.le_trans previous.1 last.forks,
        UInt64.le_trans previous.2.1 last.forward, ?_⟩
      obtain ⟨_, initialTargets, initialProposers⟩ := genesis_assigned_queues genesis
      have valid := invariant genesis.invariant
      obtain ⟨_, _, _, phase0, initialized⟩ := genesis
      have withinA := Nat.le_trans last.forks within
      have reachable := shared.append pre
      have ordered := reachable.activationExitOrder ⟨_, _, _, phase0, initialized⟩
      have capped := first.capped
        (Genesis.effectiveBalance_capped ⟨_, _, _, phase0, initialized⟩)
      have targets := first.targets initialTargets
      have paid := preKeyCharge_step caps previous.1 candidate cap
        (fun engine block after ok => by
          have charge := (CapStepR.block caps.compounding ok).2.2.2.1 previous.1
            (first.proposers initialProposers) valid.balancesMatch
            (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
              reachable.chainSteps).2
            (fun altair => (reachable.syncCommittee_activation_assigned
              ⟨_, _, _, phase0, initialized⟩ altair).1) candidate
          have summed := Finset.sum_le_sum (s := Finset.range after.validators.data.size)
            (fun i _ => charge i)
          rw [preKeyCharge_sum_range candidate a.state
            (frame_processBlock ok).registryGrows] at summed
          rw [blockLaw _ _ engine block withinA ok]
          omega)
        (fun cached after cacheOk finiteA validators balances slot carry ok => by
          have held := funded ⟨_, _, _, phase0, initialized⟩ aligned finiteA
          have cacheValid := (frame_processSlot cacheOk).invariant valid
          have cacheTargets : AssignedTargets cached := by
            obtain ⟨_, rfl⟩ := processSlot_ok cacheOk
            exact targets
          have epoch := preKeyCharge_epoch previous.1 caps.activation aligned
            (minimum_cap caps) cacheValid
            (by simpa only [ActivationExitOrder, validators] using ordered) cacheTargets
            (held.transfer (congrArg (·.data) validators) (fun i v amount found pending read low =>
              ⟨amount, by rw [balances]; exact read, low⟩))
            (by simpa only [getCurrentEpoch, slot] using finiteA) candidate cap
            (fun c d ok matched => pendingLaw c d previous.1 withinA ok matched) ok
          simpa only [preKeyCharge, validators, balances, carry] using epoch) step
      have prior := previous.2.2
      have low := UInt64.le_iff_toNat_le.mp previous.2.1
      have high := UInt64.le_iff_toNat_le.mp last.forward
      have difference : (getCurrentEpoch b.state).toNat - (getCurrentEpoch x.state).toNat =
          ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat) +
            ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) := by omega
      dsimp only [total] at prior ⊢
      simp only [previous.1, ↓reduceDIte] at paid prior
      rw [difference, Nat.mul_add]
      omega) (Nat.le_refl _)
  simpa only [Q, total, electra, ↓reduceDIte] using result.2.2.2

/-- Every stage of an epoch trace is a cap step. -/
private theorem CapStepR.epochTrace {f : Fork} {s t : BeaconState preset f}
    {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) : CapStepR config s t := by
  apply trace.transport (CapStepR config) CapStepR.refl (fun one two => one.trans two)
  intro k member a b computed
  have edge := EpochStage.action_cases.mp computed
  exact (CapStep.epochEdge edge).1

theorem CapStep.exit {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.exit ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.processDeposit
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is before Heze.
    {before : f < .hegota}
    -- The deposit `deposit` comes from a block.
    {deposit : Deposit}
    -- The deposit takes `s` to `t`.
    (ok : processDeposit config checks before s deposit = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- If the balances match the registry, it keeps the funding and threshold of unassigned keys.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- From Electra, if the balances match the registry, no charge grows.
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Before Electra, if the balances match the registry, scheduled keys keep their reserve.
      (BalancesMatch s → ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.processDeposit ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun matched held early => scheduled matched (held early)⟩

theorem CapStep.registry
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The registry updates take `s` to `t`.
    (ok : processRegistryUpdates config s = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- From Electra, under that bound, no charge grows.
      (.pectra ≤ f → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- It needs unassigned keys with funding and threshold and a finalized epoch not far future.
        UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- Before Electra, under that bound and those conditions, scheduled keys keep their reserve.
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        UnassignedEligibleBalance s → ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.registry ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun activation finite funded held early => scheduled activation finite funded (held early)⟩

theorem CapStep.blsChange {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.blsChange ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) := by
  obtain ⟨step, funded, partials, charge, _⟩ := CapStepR.consolidationRequest order ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge⟩

theorem CapStep.withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) := by
  obtain ⟨step, funded, partials, charge, _⟩ := CapStepR.withdrawalRequest ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge⟩

theorem CapStep.proposerSlashing
    -- Two states and a proposer slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing}
    -- The proposer slashing takes `s` to `t`.
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- If the proposers of the lookahead have assigned activation epochs, no charge grows.
      (AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Before Electra, it keeps the activation reserve of each scheduled key.
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.proposerSlashing ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.attesterSlashing
    -- Two states and an attester slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    -- The attester slashing takes `s` to `t`.
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- If the proposers of the lookahead have assigned activation epochs, no charge grows.
      (AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Before Electra, it keeps the activation reserve of each scheduled key.
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.attesterSlashing ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.block
    -- Two states, an execution engine and a block.
    {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- Assume ordered activation, exit and withdrawable epochs, and assigned queued partials.
      (ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        -- Assume a current epoch below `FAR_FUTURE_EPOCH` and effective balances within caps.
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        -- Assume balances that match the registry, and distinct keys.
        BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- From Electra, assume proposers of the lookahead with assigned activation epochs.
      (.pectra ≤ f → AssignedProposers s →
        -- Assume balances that match the registry, and distinct keys.
        BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- Then no charge grows.
        ∀ candidate i,
          preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Assume ordered activation, exit and withdrawable epochs.
      (ActivationExitOrder s → ExitsOrdered s →
        -- Assume capped effective balances, balances that match the registry, and distinct keys.
        EffectiveBalancesCapped s → BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              -- That activation epoch is at most the next epoch.
              v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1) →
        -- Then, before Electra, the scheduled keys keep their activation reserve.
        ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, partials, funded, charge, scheduled⟩ := CapStepR.block order ok
  exact ⟨step.toCapStep, fun held => (partials False held.at).old, funded, charge,
    fun activation exits capped matched unique bounded held earlyPectra =>
      scheduled activation exits
        (fun electra => (Nat.not_le_of_lt earlyPectra electra).elim) capped matched unique
        bounded (held earlyPectra)⟩

theorem CapStep.epoch
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- Assume a registry of at most `2^64` validators.
      (s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Assume the invariant of `s`, and a current epoch below `FAR_FUTURE_EPOCH`.
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Assume the largest effective balances of the preset are whole numbers of increments.
        MaxEffectiveBalancesAligned preset →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume assigned consolidation ends, funded unassigned keys and reserved scheduled keys.
        AssignedTargets s → UnassignedEligibleBalance s → ScheduledEligibleBalance s →
          -- Then, before Electra, keys scheduled after the next epoch of `s` keep their reserve.
          ScheduledEligibleBalance t ((getCurrentEpoch s).toNat + 1)) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.epoch ok
  exact ⟨step.toCapStep, fun held => (partials False held.at).old, funded,
    fun valid finite activation aligned caps _ unassigned held early =>
      scheduled valid finite activation aligned caps
        (fun electra => (Nat.not_le_of_lt early electra).elim) unassigned (held early)⟩

theorem CapStep.slot
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- One slot, with the epoch processing if it ends an epoch, takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- Assume a registry of at most `2^64` validators.
      (s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Assume the invariant of `s`, and a current epoch below `FAR_FUTURE_EPOCH`.
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Assume the largest effective balances of the preset are whole numbers of increments.
        MaxEffectiveBalancesAligned preset →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume assigned consolidation ends, funded unassigned keys and reserved scheduled keys.
        AssignedTargets s → UnassignedEligibleBalance s → ScheduledEligibleBalance s →
          -- Then, before Electra, the keys scheduled after the current epoch keep their reserve.
          ScheduledEligibleBalance t) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.slot ok
  exact ⟨step.toCapStep, fun held => (partials False held.at).old, funded,
    fun valid finite activation aligned caps _ unassigned held early =>
      scheduled valid finite activation aligned caps
        (fun electra => (Nat.not_le_of_lt early electra).elim) unassigned (held early)⟩

theorem CapStep.upgrade
    -- The state `s` comes with its fork.
    {s : ForkedBeaconState preset}
    -- The state `t` comes with a fork later than that of `s`.
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The next upgrade takes `s` to `t`.
    (ok : upgradeNext config checks s = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s.state t.val.state ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s.state → AssignedPartials t.val.state) ∧
      -- Assume the effective balance of each validator of `s` is at most its cap.
      ((∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.val.state) ∧
      -- Before Electra, it keeps the activation reserve of each scheduled key.
      (ScheduledEligibleBalance s.state → ScheduledEligibleBalance t.val.state) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.upgrade caps ok
  exact ⟨step.toCapStep, fun held => (partials False held.at).old, funded,
    fun held early =>
      scheduled (fun reached => (Nat.not_le_of_lt early reached).elim)
        (held (Nat.lt_trans t.property early))⟩

/-- Along a run, each step is a cap step, and the invariant of the transition is kept. -/
theorem CapStep.run
    -- A run from `s` to `t`.
    {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    -- The caps of the preset are in order.
    (caps : CapOrder preset) :
    -- The run keeps the facts of every validator.
    CapStep config s.state t.state ∧
      -- The queued partial withdrawals stay assigned.
      (AssignedPartials s.state → AssignedPartials t.state) ∧
      -- The invariant of the transition is kept.
      (Invariant s.state → Invariant t.state) ∧
      -- Assume the run starts at genesis, and the caps of the preset are aligned.
      (Genesis (config := config) (checks := checks) s →
        MaxEffectiveBalancesAligned preset →
        -- With a finite current epoch of `t`, unassigned keys keep their funding and threshold.
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  ⟨(CapStepR.run_all run caps).1.toCapStep,
    fun held => ((CapStepR.run_all run caps).2 False held.at).old,
    fun held => Run.invariant held run,
    (CapStepR.run run caps).2.2.2⟩

/-- Every stage of an epoch trace is a cap step. -/
theorem CapStep.epochTrace {f : Fork} {s t : BeaconState preset f}
    {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) : CapStep config s t :=
  (CapStepR.epochTrace trace).toCapStep

/-- A block is a cap step. -/
theorem CapStep.processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t) : CapStep config s t :=
  (CapStepR.block caps.compounding ok).1.toCapStep

/-- A slot, with its epoch transition when it ends an epoch, is a cap step. -/
theorem CapStep.advanceSlot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) : CapStep config s t :=
  (CapStepR.slot ok).1.toCapStep

/-- The upgrades due at a slot are a cap step. -/
theorem CapStep.processUpgrades {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (ok : processUpgrades config checks s = .ok t) : CapStep config s.state t.state :=
  (CapStep.upgrades caps ok).1.toCapStep

end Internal

end EthLib.Consensus
