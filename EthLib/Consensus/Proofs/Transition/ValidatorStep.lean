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
import EthLib.Consensus.Proofs.Transition.RegistryWrites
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
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset g.fork validator := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  exact (initializeBeaconStateFromEth1_withinBudget 0 (Nat.le_refl _) initialized).capped

namespace Internal

/-- Unassigned validators are unslashed.

They keep their funding and eligibility threshold until they can withdraw.

An unassigned validator with an exit has it before its activation, so it is never active. -/
def UnassignedEligibleBalance {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.activationEpoch = FAR_FUTURE_EPOCH →
    v.slashed = false ∧
      ((v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch) →
        (∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
          (v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
            preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance))

/-- From Electra, an eligible key without an exit that is not yet active keeps its reserve. -/
def ScheduledEligibleBalanceElectra {f : Fork} (s : BeaconState preset f) : Prop :=
  .pectra ≤ f → ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch = FAR_FUTURE_EPOCH →
    (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH) →
    getCurrentEpoch s < v.activationEpoch →
    ((getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
      ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧ v.slashed = false

/-- Before Electra, a scheduled key without an exit keeps its reserve until it becomes active. -/
def ScheduledEligibleBalance {f : Fork} (s : BeaconState preset f)
    (cutoff : Nat := (getCurrentEpoch s).toNat) : Prop :=
  f < .pectra → ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch = FAR_FUTURE_EPOCH →
    cutoff < v.activationEpoch.toNat → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧
      ((getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
        ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      v.slashed = false

/-- A scheduled key without an exit keeps its activation reserve until it becomes active.

The keys in scope activate after `cutoff`, and those that activate after `fund` are funded. -/
private def ScheduledFree {f : Fork} (s : BeaconState preset f)
    (cutoff : Nat := (getCurrentEpoch s).toNat)
    (fund : Nat := (getCurrentEpoch s).toNat + 1) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH →
    cutoff < v.activationEpoch.toNat → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧
      (fund < v.activationEpoch.toNat →
        ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      v.slashed = false

private theorem ScheduledFree.mono {f : Fork} {s : BeaconState preset f}
    {cutoff cutoff' fund fund' : Nat} (held : ScheduledFree s cutoff fund)
    (later : cutoff ≤ cutoff') (funded : fund ≤ fund') : ScheduledFree s cutoff' fund' := by
  intro i v found exit future assigned
  obtain ⟨minimum, funding, unslashed⟩ :=
    held i v found exit (Nat.lt_of_le_of_lt later future) assigned
  exact ⟨minimum, fun distant => funding (Nat.lt_of_le_of_lt funded distant), unslashed⟩

private theorem ScheduledFree.carry {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {cutoff fund : Nat}
    (held : ScheduledFree s cutoff fund)
    (validators : t.validators.data = s.validators.data)
    (balances : t.balances.data = s.balances.data) :
    ScheduledFree t cutoff fund := by
  intro i v found exit future assigned
  rw [balances]
  exact held i v (validators ▸ found) exit future assigned

private theorem ScheduledFree.restrict {f : Fork} {s : BeaconState preset f}
    {before after : Nat} (held : ScheduledFree s before) (later : before ≤ after) :
    ScheduledFree s after :=
  held.mono later (Nat.le_refl _)

private theorem ScheduledFree.reframe {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {before after : Nat}
    (held : ScheduledFree s before) (later : before ≤ after)
    (forward : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    (validators : t.validators.data = s.validators.data)
    (balances : t.balances.data = s.balances.data) :
    ScheduledFree t after :=
  (held.carry validators balances).mono later (Nat.succ_le_succ forward)

/-- A validator that exits before it activates, is not slashed, and can withdraw at the epoch.

Such a validator is never active, and it can no longer be slashed. -/
abbrev StrandedWithdrawable (epoch : Epoch) (v : Validator) : Prop :=
  v.exitEpoch < v.activationEpoch ∧ v.slashed = false ∧ v.withdrawableEpoch ≤ epoch

/-- A validator that can withdraw at an epoch can still withdraw at any later epoch. -/
private theorem StrandedWithdrawable.mono {early late : Epoch} {v : Validator}
    (held : StrandedWithdrawable early v) (later : early ≤ late) :
    StrandedWithdrawable late v :=
  ⟨held.1, held.2.1, UInt64.le_trans held.2.2 later⟩

/-- Two states at the same slot are at the same epoch. -/
private theorem epoch_of_slot {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (slot : t.slot = s.slot) :
    getCurrentEpoch t = getCurrentEpoch s := by
  simp only [getCurrentEpoch, slot]

/-- A state at the same slot is not at an earlier epoch. -/
private theorem forward_of_slot {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (slot : t.slot = s.slot) :
    getCurrentEpoch s ≤ getCurrentEpoch t :=
  UInt64.le_of_eq (epoch_of_slot slot).symm

/-- A live candidate owns capped funding; assignment replaces it by a permanent MEB charge.

A candidate whose exit comes before its activation is never active.

It owes the same charge until it can withdraw, and nothing after, unless it is slashed.

With the valued flag, an assigned key owes its capped funding while neither active nor exited.

After that it owes nothing. -/
def preKeyCharge {f : Fork} (candidate : Nat → Bool)
    (s : BeaconState preset f) (i : Nat) (valued : Bool := false) : Nat :=
  if candidate i then
    ((s.validators.data[i]?).map fun v =>
      if StrandedWithdrawable (getCurrentEpoch s) v then 0
      else if v.activationEpoch = FAR_FUTURE_EPOCH then
        max v.effectiveBalance.toNat
          (min ((s.balances.data[i]?.map UInt64.toNat).getD 0)
            (withdrawalMaxEffectiveBalance preset f v).toNat)
      else match valued with
        | false => preset.MAX_EFFECTIVE_BALANCE.toNat
        | true =>
          if getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch then
            max v.effectiveBalance.toNat
              (min ((s.balances.data[i]?.map UInt64.toNat).getD 0)
                (withdrawalMaxEffectiveBalance preset f v).toNat)
          else 0).getD 0
  else 0

/-- Every epoch is at most the far-future epoch. -/
private theorem le_far (e : Epoch) : e ≤ FAR_FUTURE_EPOCH :=
  UInt64.le_iff_toNat_le.mpr (by
    have := e.toNat_lt
    change _ ≤ 18446744073709551615
    omega)

/-- A valued charge falls when the epoch moves on and the funding grows by at most the credit. -/
private theorem valued_le {early late : Epoch} {v : Validator} {before after credit : Nat}
    (forward : early ≤ late) (paid : after ≤ before + credit) :
    (if late < v.activationEpoch ∧ late < v.exitEpoch then after else 0) ≤
      (if early < v.activationEpoch ∧ early < v.exitEpoch then before else 0) + credit := by
  by_cases live : late < v.activationEpoch ∧ late < v.exitEpoch
  · rw [ite_eq_left live, ite_eq_left ⟨UInt64.lt_of_le_of_lt forward live.1,
      UInt64.lt_of_le_of_lt forward live.2⟩]
    exact paid
  · rw [ite_eq_right live]
    exact Nat.zero_le _

/-- A step that writes only the registry fields keeps the proposer activated. -/
private theorem ProposerActivated.ofWrites {f : Fork} {s t : BeaconState preset f}
    (held : ProposerActivated s) (writes : WritesRegistry s t) (life : RegistryLifecycle s t) :
    ProposerActivated t :=
  held.transfer life (writes.keeps (R := fun a b => b.slot = a.slot) fun _ _ => rfl)
    (writes.keeps (R := fun a b => b.proposerLookahead = a.proposerLookahead) fun _ _ => rfl)

/-- An unassigned validator that is not stranded has no exit. -/
private theorem exitEpoch_far_of_unstranded {v : Validator}
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH)
    (unstranded : ¬ v.exitEpoch < v.activationEpoch) :
    v.exitEpoch = FAR_FUTURE_EPOCH := by
  rw [pending] at unstranded
  have bound := v.exitEpoch.toNat_lt
  have low := mt UInt64.lt_iff_toNat_lt.mpr unstranded
  apply UInt64.toNat_inj.mp
  change v.exitEpoch.toNat = 18446744073709551615
  change ¬ v.exitEpoch.toNat < 18446744073709551615 at low
  omega

/-- A validator without an exit is not stranded. -/
private theorem unstranded_of_exit {v : Validator} (exit : v.exitEpoch = FAR_FUTURE_EPOCH) :
    ¬ v.exitEpoch < v.activationEpoch := by
  rw [exit]
  intro far
  have low := UInt64.lt_iff_toNat_lt.mp far
  have bound := v.activationEpoch.toNat_lt
  change 18446744073709551615 < _ at low
  omega

/-- Each validator with an exit and no activation epoch has its exit before the epoch. -/
private def StrandedBefore {f : Fork} (s : BeaconState preset f) (epoch : Epoch) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.activationEpoch = FAR_FUTURE_EPOCH → v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch < epoch

private theorem StrandedBefore.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {epoch : Epoch} {i : Nat} {w : Validator} (held : StrandedBefore s epoch)
    (set : s.setValidatorAt i w = .ok t)
    (kept : w.activationEpoch = FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.exitEpoch < epoch) :
    StrandedBefore t epoch := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j u read pending exited
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at read
  split at read
  · cases read
    exact kept pending exited
  · exact held j u read pending exited

/-- When each exit is ordered or passed, every stranded exit comes before any later epoch. -/
private theorem StrandedBefore.of_passed {f : Fork} {s : BeaconState preset f} {epoch : Epoch}
    (passed : ActivationExitOrPassed s) (later : getCurrentEpoch s < epoch) :
    StrandedBefore s epoch := by
  intro i v found pending exited
  rcases passed v (Array.mem_of_getElem? found) with ordered | gone
  · exact (exited (exitEpoch_far_of_unstranded pending (UInt64.not_lt.mpr ordered))).elim
  · exact UInt64.lt_of_le_of_lt gone later

private theorem preKeyCharge_balance {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (credit : Nat → Nat)
    (growth : ∀ i, ((t.balances.data[i]?.map UInt64.toNat).getD 0) ≤
      ((s.balances.data[i]?.map UInt64.toNat).getD 0) + credit i) :
    ∀ i, preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued + credit i := by
  intro i
  have paid := growth i
  unfold preKeyCharge
  rw [same]
  split
  · cases found : s.validators.data[i]? with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      by_cases gone : StrandedWithdrawable (getCurrentEpoch s) v
      · rw [ite_eq_left (gone.mono forward), ite_eq_left gone]
        omega
      · rw [ite_eq_right gone]
        split
        · omega
        · by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
          · simp only [pending, ↓reduceIte]
            omega
          · simp only [pending, ↓reduceIte]
            cases valued <;> dsimp only
            · omega
            · exact valued_le forward (by omega)
  · omega

private theorem preKeyCharge_same {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (balances : t.balances = s.balances) (epoch : getCurrentEpoch t = getCurrentEpoch s) :
    ∀ i, preKeyCharge candidate t i valued = preKeyCharge candidate s i valued := by
  intro i
  simp only [preKeyCharge, same, balances, epoch]

/-- Two states with the same registry, balances and epoch owe the same charges. -/
private theorem preKeyCharge_congr {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (balances : t.balances.data = s.balances.data)
    (epoch : getCurrentEpoch t = getCurrentEpoch s) :
    ∀ i, preKeyCharge candidate t i valued = preKeyCharge candidate s i valued := by
  intro i
  unfold preKeyCharge
  rw [same, balances, epoch]

private theorem preKeyCharge_sum_range {f : Fork} (valued : Bool) (candidate : Nat → Bool)
    (s : BeaconState preset f) {size : Nat} (contains : s.validators.data.size ≤ size) :
    (∑ i ∈ Finset.range size, preKeyCharge candidate s i valued) =
      ∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i valued := by
  symm
  apply Finset.sum_subset (Finset.range_mono contains)
  intro i _ outside
  have absent : s.validators.data[i]? = none := Array.getElem?_eq_none (by
    simpa only [Finset.mem_range, not_lt] using outside)
  simp only [preKeyCharge, absent, Option.map_none, Option.getD_none, ite_self]

private theorem preKeyCharge_notRaised {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (lowered : ∀ i, BalanceNotRaised i s t) :
    ∀ i, preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued := by
  have growth := preKeyCharge_balance valued candidate same forward (fun _ => 0) (by
    intro i
    cases after : t.balances.data[i]? with
    | none => simp only [Option.map_none, Option.getD_none, Nat.zero_le]
    | some b =>
      obtain ⟨a, before, low⟩ := lowered i b after
      simpa only [after, before, Option.map_some, Option.getD_some, Nat.add_zero] using
        UInt64.le_iff_toNat_le.mp low)
  simpa only [Nat.add_zero] using growth

private theorem preKeyCharge_of_live_balances {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (epoch : getCurrentEpoch t = getCurrentEpoch s) (matched : BalancesMatch s)
    (balances : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      (v.activationEpoch = FAR_FUTURE_EPOCH ∨
        (valued = true ∧ getCurrentEpoch s < v.activationEpoch)) → ∀ balance,
      s.balances.data[i]? = some balance → t.balances.data[i]? = some balance) :
    ∀ i, preKeyCharge candidate t i valued = preKeyCharge candidate s i valued := by
  intro i
  cases found : s.validators.data[i]? with
  | none => simp only [preKeyCharge, same, epoch, found, Option.map_none, Option.getD_none]
  | some v =>
    by_cases live : v.activationEpoch = FAR_FUTURE_EPOCH ∨
        (valued = true ∧ getCurrentEpoch s < v.activationEpoch)
    · have inside : i < s.balances.data.size := by
        rw [matched]
        exact (Array.getElem?_eq_some_iff.mp found).1
      have read := Array.getElem?_eq_getElem inside
      simp only [preKeyCharge, same, epoch, found, Option.map_some,
        Option.getD_some, read, balances i v found live _ read]
    · -- The charge of the other keys does not read the balance.
      have pending : v.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far => live (.inl far)
      simp only [preKeyCharge, same, epoch, found, pending, ↓reduceIte, Option.map_some,
        Option.getD_some]
      cases valued
      · rfl
      · have early : ¬ getCurrentEpoch s < v.activationEpoch := fun lt => live (.inr ⟨rfl, lt⟩)
        simp only [early, false_and, ↓reduceIte]

/-- At genesis, unassigned validators are funded and none is eligible yet. -/
private theorem genesis_unassigned_eligible_balance {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    UnassignedEligibleBalance g.state := by
  intro i v found pending
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  obtain ⟨funded, unassigned, unslashed⟩ := initializeBeaconStateFromEth1_unassigned_eligibility
    initialized i v found pending
  exact ⟨unslashed, fun _ => ⟨funded, fun assigned => False.elim (assigned unassigned)⟩⟩

/-- The reserve of an unassigned validator without an exit, or that cannot withdraw yet. -/
private theorem UnassignedEligibleBalance.reserve {f : Fork} {s : BeaconState preset f}
    (held : UnassignedEligibleBalance s) (i : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v)
    (reserved : v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) :
    (∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      (v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance) ∧ v.slashed = false :=
  ⟨((held i v found pending).2 reserved).1, ((held i v found pending).2 reserved).2,
    (held i v found pending).1⟩

private theorem UnassignedEligibleBalance.transfer {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    (held : UnassignedEligibleBalance s) (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (same : t.validators.data = s.validators.data)
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v →
      (v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch) →
      v.activationEpoch = FAR_FUTURE_EPOCH →
      s.balances.data[i]? = some b → v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
    UnassignedEligibleBalance t := by
  intro i v found pending
  have before := same ▸ found
  obtain ⟨unslashed, reserve⟩ := held i v before pending
  refine ⟨unslashed, fun reserved => ?_⟩
  have exit := reserved.imp_right fun early => UInt64.lt_of_le_of_lt forward early
  obtain ⟨⟨b, read, low⟩, eligible⟩ := reserve exit
  exact ⟨balances i v b before exit pending read low, eligible⟩

private theorem UnassignedEligibleBalance.setBalance {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : UnassignedEligibleBalance s)
    (floor : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → v.effectiveBalance ≤ amount)
    (ok : s.setBalance index amount = .ok t) : UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setBalance_ok ok
  apply held.transfer (t := s.putBalance index.toNat inside amount) (UInt64.le_refl _) rfl
  intro i v b found _ pending read low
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

private theorem UnassignedEligibleBalance.decrease {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : UnassignedEligibleBalance s)
    (assigned : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : decreaseBalance s index amount = .ok t) : UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (Uint64.saturatingSub s.balances.data[index.toNat] amount)) (UInt64.le_refl _) rfl
  intro i v b found _ pending read low
  have different : index.toNat ≠ i := by
    rintro rfl
    exact assigned v found pending
  refine ⟨b, ?_, low⟩
  simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, different] using read

private theorem UnassignedEligibleBalance.add {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (held : UnassignedEligibleBalance s) (matched : BalancesMatch s)
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s key credentials amount extras = .ok t) :
    UnassignedEligibleBalance t := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have sizes : s.validators.data.size = s.balances.data.size := matched.symm
  have slot : t.slot = s.slot := addValidatorToRegistry_slot ok
  intro i v found pending
  rw [validators, Array.getElem?_push] at found
  split at found
  · rename_i equal
    cases found
    refine ⟨rfl, fun _ => ⟨⟨amount, ?_, ?_⟩, fun impossible => (impossible rfl).elim⟩⟩
    · simp [balances, equal, sizes]
    · apply UInt64.le_iff_toNat_le.mpr
      change (min (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT) _).toNat ≤ amount.toNat
      rw [UInt64.toNat_min]
      apply Nat.le_trans (Nat.min_le_left _ _)
      exact UInt64.le_iff_toNat_le.mp (UInt64.sub_le (Base.Uint64.mod_le _ _))
  · rename_i different
    obtain ⟨unslashed, reserve⟩ := held i v found pending
    refine ⟨unslashed, fun exit => ?_⟩
    obtain ⟨⟨b, read, low⟩, eligible⟩ :=
      reserve (by simpa only [getCurrentEpoch, slot] using exit)
    exact ⟨⟨b, by simpa [balances, Array.getElem?_push, ← sizes, different] using read, low⟩,
      eligible⟩

private theorem UnassignedEligibleBalance.setValidatorAt {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v w : Validator}
    (held : UnassignedEligibleBalance s) (found : getValidatorAt s i = .ok v)
    (set : s.setValidatorAt i w = .ok t)
    (kept : w.activationEpoch = FAR_FUTURE_EPOCH → v.activationEpoch = FAR_FUTURE_EPOCH ∧
      (v.slashed = false → w.slashed = false) ∧
      ((w.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < w.withdrawableEpoch) →
        (v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch) ∧
        w.effectiveBalance ≤ v.effectiveBalance ∧
        (w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
          preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance))) :
    UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j old read pending
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at read
  split at read
  · rename_i equal
    subst j
    cases read
    obtain ⟨before, flag, reserve⟩ := kept pending
    obtain ⟨unslashed, funding⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) before
    refine ⟨flag unslashed, fun exit => ?_⟩
    obtain ⟨unexited, lower, eligible⟩ := reserve exit
    obtain ⟨⟨b, located, funded⟩, _⟩ := funding unexited
    exact ⟨⟨b, located, UInt64.le_trans lower funded⟩, eligible⟩
  · exact held j old read pending

private theorem queueForActivation_eligibility {f : Fork} {s : BeaconState preset f}
    {v w : Validator}
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    (eligible : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance)
    (ok : queueForActivation s v = .ok w) :
    w.effectiveBalance = v.effectiveBalance ∧ w.activationEpoch = v.activationEpoch ∧
      w.slashed = v.slashed ∧
      (w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance) := by
  unfold queueForActivation at ok
  split at ok
  · rename_i queued
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
      pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    refine ⟨rfl, rfl, rfl, fun _ => ?_⟩
    unfold isEligibleForActivationQueue at queued
    split at queued
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at queued
      exact UInt64.le_trans activation queued.2
    · simp only [Bool.and_eq_true, beq_iff_eq] at queued
      exact UInt64.le_of_eq queued.2.symm
  · cases ok
    exact ⟨rfl, rfl, rfl, eligible⟩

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

private theorem ScheduledFree.transferAt {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {cutoff fund : Nat}
    (held : ScheduledFree s cutoff fund)
    (same : t.validators.data = s.validators.data)
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH →
      fund < v.activationEpoch.toNat →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH → s.balances.data[i]? = some b →
      v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
    ScheduledFree t cutoff fund := by
  intro i v found exit future assigned
  have before := same ▸ found
  obtain ⟨minimum, funding, unslashed⟩ := held i v before exit future assigned
  refine ⟨minimum, fun distant => ?_, unslashed⟩
  obtain ⟨b, read, low⟩ := funding distant
  exact balances i v b before exit distant assigned read low

private theorem ScheduledFree.transfer {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    (held : ScheduledFree s)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (same : t.validators.data = s.validators.data)
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH →
      (getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH → s.balances.data[i]? = some b →
      v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
    ScheduledFree t := by
  have mono := UInt64.le_iff_toNat_le.mp forward
  exact (held.transferAt same balances).mono mono (Nat.succ_le_succ mono)

private theorem ScheduledFree.increase {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : ScheduledFree s)
    (ok : increaseBalance s index amount = .ok t) : ScheduledFree t := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (s.balances.data[index.toNat] + amount)) (UInt64.le_refl _) rfl
  intro i v b _ _ _ _ read low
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
  intro i v b found _ future _ read low
  have different : index.toNat ≠ i := by
    rintro rfl
    have le := UInt64.le_iff_toNat_le.mp (active v found)
    omega
  refine ⟨b, ?_, low⟩
  simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, different] using read

private theorem ScheduledFree.setBalanceAt {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64} {cutoff fund : Nat}
    (held : ScheduledFree s cutoff fund)
    (floor : ∀ v, s.validators.data[index.toNat]? = some v →
      cutoff < v.activationEpoch.toNat → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      v.effectiveBalance ≤ amount)
    (ok : s.setBalance index amount = .ok t) : ScheduledFree t cutoff fund := by
  obtain ⟨inside, rfl⟩ := setBalance_ok ok
  intro i v found exit future assigned
  obtain ⟨minimum, funding, unslashed⟩ := held i v found exit future assigned
  refine ⟨minimum, fun distant => ?_, unslashed⟩
  by_cases same : index.toNat = i
  · subst i
    exact ⟨amount, by simp [BeaconState.putBalance], floor v found future assigned⟩
  · obtain ⟨b, read, low⟩ := funding distant
    refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem ScheduledFree.setBalance {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : ScheduledFree s)
    (floor : ∀ v, s.validators.data[index.toNat]? = some v →
      getCurrentEpoch s < v.activationEpoch → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      v.effectiveBalance ≤ amount)
    (ok : s.setBalance index amount = .ok t) : ScheduledFree t := by
  have result := held.setBalanceAt
    (fun v found future assigned => floor v found (UInt64.lt_iff_toNat_lt.mpr future) assigned) ok
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact result

private theorem ScheduledFree.effective {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v : Validator} {balance result : Gwei}
    (held : ScheduledFree s ((getCurrentEpoch s).toNat + 1))
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (caps : ∀ v ∈ s.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v)
    (found : getValidatorAt s i = .ok v) (read : getBalanceAt s i = .ok balance)
    (scalar : updatedEffectiveBalance preset (withdrawalMaxEffectiveBalance preset f v)
      balance v.effectiveBalance = .ok result)
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    ScheduledFree t ((getCurrentEpoch s).toNat + 1) := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j w located exit future assigned
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at located
  split at located
  · rename_i equal
    subst j
    cases located
    obtain ⟨minimum, funding, unslashed⟩ :=
      held i v (getValidatorAt_eq_ok_iff.mp found) exit future assigned
    obtain ⟨b, owned, funded⟩ := funding future
    have equal := Option.some.inj (owned.symm.trans (getBalanceAt_eq_ok_iff.mp read))
    subst b
    refine ⟨updatedEffectiveBalance_minimum aligned minimum (UInt64.le_trans minimum funded)
      (caps v (mem_of_getValidatorAt found)) scalar, fun _ => ⟨balance, owned, ?_⟩, unslashed⟩
    rcases updatedEffectiveBalance_eq_or_le scalar with rfl | ⟨lower, _⟩
    · exact funded
    · exact lower
  · exact held j w located exit future assigned

private theorem ScheduledFree.setValidatorAt {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {w : Validator}
    (held : ScheduledFree s) (set : s.setValidatorAt i w = .ok t)
    (kept : w.exitEpoch = FAR_FUTURE_EPOCH → getCurrentEpoch s < w.activationEpoch →
      w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance ∧
        ((getCurrentEpoch s).toNat + 1 < w.activationEpoch.toNat →
          ∃ b, s.balances.data[i]? = some b ∧ w.effectiveBalance ≤ b) ∧ w.slashed = false) :
    ScheduledFree t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j old read exit future assigned
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at read
  split at read
  · rename_i equal
    subst j
    cases read
    exact kept exit (UInt64.lt_iff_toNat_lt.mpr future) assigned
  · exact held j old read exit future assigned

private theorem ScheduledFree.setValidatorAt_kept {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v w : Validator}
    (held : ScheduledFree s) (found : getValidatorAt s i = .ok v)
    (set : s.setValidatorAt i w = .ok t)
    (epoch : w.activationEpoch = v.activationEpoch)
    (effective : w.effectiveBalance = v.effectiveBalance)
    (flag : w.slashed = v.slashed)
    (exits : w.exitEpoch = FAR_FUTURE_EPOCH → v.exitEpoch = FAR_FUTURE_EPOCH) :
    ScheduledFree t := by
  apply held.setValidatorAt set
  intro exit future assigned
  obtain ⟨minimum, funding, unslashed⟩ := held i v
    (getValidatorAt_eq_ok_iff.mp found) (exits exit)
    (by simpa only [epoch] using UInt64.lt_iff_toNat_lt.mp future) (epoch ▸ assigned)
  simpa only [epoch, effective, flag] using And.intro minimum (And.intro funding unslashed)

private theorem ScheduledFree.add {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (held : ScheduledFree s) (matched : BalancesMatch s)
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s key credentials amount extras = .ok t) :
    ScheduledFree t := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have slot : t.slot = s.slot := addValidatorToRegistry_slot ok
  intro i v found exit future assigned
  rw [validators, Array.getElem?_push] at found
  split at found
  · cases found
    exact (assigned rfl).elim
  · rename_i different
    have input := held i v found exit (by simpa only [getCurrentEpoch, slot] using future) assigned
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

private theorem UnassignedEligibleBalance.effective {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v : Validator} {balance result : Gwei}
    (held : UnassignedEligibleBalance s)
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (caps : ∀ v ∈ s.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v)
    (found : getValidatorAt s i = .ok v) (read : getBalanceAt s i = .ok balance)
    (scalar : updatedEffectiveBalance preset (withdrawalMaxEffectiveBalance preset f v)
      balance v.effectiveBalance = .ok result)
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j w located pending
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at located
  split at located
  · rename_i equal
    subst j
    cases located
    refine ⟨(held i v (getValidatorAt_eq_ok_iff.mp found) pending).1, fun exit => ?_⟩
    obtain ⟨⟨b, owned, funded⟩, eligible, _⟩ :=
      held.reserve i v (getValidatorAt_eq_ok_iff.mp found) exit pending
    have equal := Option.some.inj (owned.symm.trans (getBalanceAt_eq_ok_iff.mp read))
    subst b
    refine ⟨⟨balance, owned, ?_⟩, ?_⟩
    · rcases updatedEffectiveBalance_eq_or_le scalar with rfl | ⟨lower, _⟩
      · exact funded
      · exact lower
    · intro queued
      have old := eligible queued
      exact updatedEffectiveBalance_minimum aligned old (UInt64.le_trans old funded)
        (caps v (mem_of_getValidatorAt found)) scalar
  · exact held j w located pending

private theorem UnassignedEligibleBalance.withdrawals {f : Fork}
    {s t : BeaconState preset f} {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (held : UnassignedEligibleBalance s)
    (same : t.validators.data = s.validators.data)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v)
    (unwithdrawable : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      (v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch) →
      v.activationEpoch = FAR_FUTURE_EPOCH → getCurrentEpoch s < v.withdrawableEpoch)
    (unqueued : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → ∀ electra : .pectra ≤ f,
        ∀ pending ∈ (s.pendingPartialWithdrawals electra).data,
          pending.validatorIndex.toNat ≠ i)
    (ok : processWithdrawals s capella payload = .ok t) : UnassignedEligibleBalance t := by
  apply held.transfer
    (by simp only [getCurrentEpoch, (frame_processWithdrawals ok).slot, UInt64.le_refl]) same
  intro i v b found exit pending read low
  obtain ⟨later, located, retained⟩ := processWithdrawals_capped ok found
    (unwithdrawable i v found exit pending) (unqueued i v found pending) b read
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

/-- An unslashed validator without an activation earns nothing for the previous epoch. -/
private theorem ineligible_of_unassigned {f : Fork} {s : BeaconState preset f} {v : Validator}
    (reserved : v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) (unslashed : v.slashed = false) :
    isEligibleValidator (getPreviousEpoch s) v = .ok false := by
  have inactive : isActiveValidator v (getPreviousEpoch s) = false := by
    simp only [isActiveValidator, pending, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases later : FAR_FUTURE_EPOCH ≤ getPreviousEpoch s
    · apply Or.inr
      have high := UInt64.le_iff_toNat_le.mp later
      intro less
      have low := UInt64.lt_iff_toNat_lt.mp less
      change 18446744073709551615 ≤ (getPreviousEpoch s).toNat at high
      rcases reserved with exit | early
      · have bound := v.exitEpoch.toNat_lt
        omega
      · have previous := UInt64.le_iff_toNat_le.mp (getPreviousEpoch_le s)
        have below := UInt64.lt_iff_toNat_lt.mp early
        have bound := v.withdrawableEpoch.toNat_lt
        omega
    · exact Or.inl later
  simp [isEligibleValidator, inactive, unslashed, pure, Except.pure]

private theorem UnassignedEligibleBalance.ineligible {f : Fork} {s : BeaconState preset f}
    {i : Nat} {v : Validator} (held : UnassignedEligibleBalance s)
    (found : s.validators.data[i]? = some v)
    (reserved : v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) :
    isEligibleValidator (getPreviousEpoch s) v = .ok false :=
  ineligible_of_unassigned reserved pending (held.reserve i v found reserved pending).2.2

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
    (found : s.validators.data[i]? = some v)
    (exit : v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH)
    (read : s.balances.data[i]? = some b) : t.balances.data[i]? = some b :=
  rewardsAltair_ineligible_balance altair indexable ok found
    (held.ineligible found exit pending) read

private theorem ScheduledFree.ineligible {f : Fork} {s : BeaconState preset f}
    (held : ScheduledFree s)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    (exit : v.exitEpoch = FAR_FUTURE_EPOCH)
    (future : getCurrentEpoch s < v.activationEpoch)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    isEligibleValidator (getPreviousEpoch s) v = .ok false := by
  have unslashed := (held i v found exit (UInt64.lt_iff_toNat_lt.mp future) assigned).2.2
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
  intro i v b found exit future assigned read low
  exact ⟨b, rewardsAltair_ineligible_balance altair indexable ok found
    (held.ineligible found exit (UInt64.lt_iff_toNat_lt.mpr (by omega)) assigned) read, low⟩

private theorem UnassignedEligibleBalance.rewardsAltair {f : Fork}
    {s t : BeaconState preset f} (altair : .altair ≤ f) (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) : UnassignedEligibleBalance t := by
  apply held.transfer
    (by rw [processRewardsAndPenalties_frame ok]; exact UInt64.le_refl _)
    (by rw [processRewardsAndPenalties_frame ok])
  intro i v b found exit pending read low
  exact ⟨b, held.rewardsAltair_balance altair indexable ok found exit pending read, low⟩

/-- An unassigned validator that still owes a charge keeps its reserve.

It has no exit, or it cannot withdraw yet. -/
private theorem reserved_of_owing {epoch : Epoch} {v : Validator}
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) (unslashed : v.slashed = false)
    (owing : ¬ StrandedWithdrawable epoch v) :
    v.exitEpoch = FAR_FUTURE_EPOCH ∨ epoch < v.withdrawableEpoch := by
  by_cases stranded : v.exitEpoch < v.activationEpoch
  · exact .inr (UInt64.not_le.mp fun withdrawn => owing ⟨stranded, unslashed, withdrawn⟩)
  · exact .inl (exitEpoch_far_of_unstranded pending stranded)

/-- From Altair, the rewards raise no balance of a validator not active at the previous epoch.

It is not among the participants of any flag, and the inactivity deltas hold no reward. -/
private theorem rewardsAltair_inactive_balance {f : Fork}
    {s t : BeaconState preset f} (altair : .altair ≤ f) (indexable : s.RegistryIndexable)
    (ok : processRewardsAndPenalties config s = .ok t) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v)
    (inactive : isActiveValidator v (getPreviousEpoch s) = false) :
    ((t.balances.data[i]?.map UInt64.toNat).getD 0) ≤
      ((s.balances.data[i]?.map UInt64.toNat).getD 0) := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · obtain rfl := Except.ok.inj ((processRewardsAndPenalties_genesis config genesis).symm.trans ok)
    exact Nat.le_refl _
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨flags, inactivity, flagged, penalized, balances⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis ok
  -- No set of deltas holds a reward for the validator.
  have zero (delta) (member : delta ∈ flags ++ [inactivity]) : delta.1.getD i 0 = 0 := by
    rcases List.mem_append.mp member with flag | last
    · obtain ⟨j, _, computed⟩ := mapM_ok_mem flagged _ flag
      obtain ⟨participating, _, _, participatingOk, _, _, entries⟩ :=
        getFlagIndexDeltas_getD indexable computed
      obtain ⟨eligible, _, empty, rewarded⟩ := entries i inside
      cases eligible with
      | false => exact (empty rfl).1
      | true =>
        obtain ⟨_, _, _, absent⟩ := rewarded rfl
        refine (absent fun member => ?_).1
        have active := (mem_getUnslashedParticipatingIndices participatingOk _ member).1
        rw [mem_getActiveValidatorIndices_of_indexable indexable] at active
        obtain ⟨w, located, live⟩ := active
        rw [toNat_toUInt64_of_indexable indexable inside, found, Option.some.injEq] at located
        subst w
        rw [inactive] at live
        exact Bool.false_ne_true live
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨_, _, entries⟩ := getInactivityPenaltyDeltas_getD_of_altair altair indexable
        penalized
      obtain ⟨_, _, reward, _⟩ := entries i inside
      exact reward
  -- Without a reward, each set of deltas lowers the balance or keeps it.
  have folded : ∀ (ds : List (Array Gwei × Array Gwei)) (c : Gwei),
      (∀ d ∈ ds, d.1.getD i 0 = 0) →
      (ds.foldl (fun balance delta =>
        Uint64.saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) c).toNat ≤
        c.toNat := by
    intro ds
    induction ds with
    | nil => exact fun _ _ => Nat.le_refl _
    | cons d ds ih =>
      intro c empty
      simp only [List.foldl_cons, empty d List.mem_cons_self, UInt64.add_zero]
      refine (ih _ fun d member => empty d (List.mem_cons_of_mem _ member)).trans ?_
      rw [Uint64.toNat_saturatingSub]
      exact Nat.sub_le _ _
  have value := (balances i).1 inside
  rw [value]
  cases read : s.balances.data[i]? with
  | none => exact Nat.le_refl _
  | some b => exact folded _ b zero

private theorem preKeyCharge_rewardsAltair {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) (altair : .altair ≤ f)
    (indexable : s.RegistryIndexable) (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) :
    ∀ i, preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued := by
  have registry : t.validators.data = s.validators.data := by
    rw [processRewardsAndPenalties_frame ok]
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    rw [processRewardsAndPenalties_frame ok]
    rfl
  intro i
  cases found : s.validators.data[i]? with
  | none => simp only [preKeyCharge, registry, found, Option.map_none, Option.getD_none,
      ite_self, Nat.le_refl]
  | some v =>
    by_cases gone : StrandedWithdrawable (getCurrentEpoch s) v
    · simp only [preKeyCharge, registry, epoch, found, Option.map_some, ite_eq_left gone,
        ite_self, Option.getD_some, Nat.le_refl]
    by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
    · have unslashed := (held i v found pending).1
      have exit := reserved_of_owing pending unslashed gone
      obtain ⟨⟨b, read, _⟩, _⟩ := held.reserve i v found exit pending
      have same := held.rewardsAltair_balance altair indexable ok found exit pending read
      simp only [preKeyCharge, registry, epoch, found, read, same, Nat.le_refl]
    · simp only [preKeyCharge, registry, epoch, found, Option.map_some, Option.getD_some,
        pending, ↓reduceIte, ite_eq_right gone]
      split
      · cases valued <;> dsimp only
        · exact Nat.le_refl _
        · -- A key that activates after the epoch was not active at the previous one.
          by_cases live : getCurrentEpoch s < v.activationEpoch ∧
              getCurrentEpoch s < v.exitEpoch
          · have inactive : isActiveValidator v (getPreviousEpoch s) = false := by
              simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              exact .inl (UInt64.not_le.mpr
                (UInt64.lt_of_le_of_lt (getPreviousEpoch_le s) live.1))
            have lower := rewardsAltair_inactive_balance altair indexable ok found inactive
            rw [ite_eq_left live, ite_eq_left live]
            omega
          · rw [ite_eq_right live, ite_eq_right live]
      · exact Nat.le_refl _

private theorem preKeyCharge_slashings {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) (ok : processSlashings s = .ok t) :
    ∀ i, preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued :=
  preKeyCharge_notRaised valued candidate (by rw [processSlashings_frame ok])
    (by rw [processSlashings_frame ok]; exact UInt64.le_refl _)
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
      (computed : getAttestationComponentDeltas config s attestations = .ok deltas) :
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
  apply held.transfer
    (by rw [processRewardsAndPenalties_frame ok]; exact UInt64.le_refl _)
    (by rw [processRewardsAndPenalties_frame ok])
  intro i v b found exit pending read low
  obtain ⟨c, located, raised⟩ := rewardsPhase0_ineligible_balance (Nat.lt_of_not_le altair)
    ok found (held.ineligible found exit pending) read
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
  intro i v b found exit future assigned read low
  obtain ⟨c, located, raised⟩ := rewardsPhase0_ineligible_balance (Nat.lt_of_not_le altair)
    ok found (held.ineligible found exit (UInt64.lt_iff_toNat_lt.mpr (by omega)) assigned) read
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
  apply held.transfer (by rw [processSlashings_frame ok]; exact UInt64.le_refl _)
    (by rw [processSlashings_frame ok])
  intro i v b found exit pending read low
  exact ⟨b, slashings_unslashed_balance indexable ok found (held i v found pending).1 read, low⟩

private theorem ScheduledFree.slashings {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (held : ScheduledFree s) (ok : processSlashings s = .ok t) :
    ScheduledFree t := by
  have same : t.validators.data = s.validators.data := by rw [processSlashings_frame ok]
  have slot : t.slot = s.slot := by rw [processSlashings_frame ok]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl]) same _
  intro i v b found exit future assigned read low
  exact ⟨b, slashings_unslashed_balance indexable ok found
    (held i v found exit (by omega) assigned).2.2 read, low⟩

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
  apply held.transfer (forward_of_slot (frame_processAttestation ok).slot)
    (congrArg (·.data) (processAttestation_registry ok).1)
  intro i v b _ _ _ read low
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
  intro i v b _ _ _ _ read low
  obtain ⟨c, located, raised⟩ := attestation_balance_not_lowered ok i b read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem sync_member_not_unassigned {f : Fork} {s : BeaconState preset f}
    {altair : .altair ≤ f ∧ f < .pq} {members : Array ValidatorIndex}
    (mapped : (s.currentSyncCommittee altair).value.pubkeys.toArray.mapM
      (validatorIndexOfPubkey s) = .ok members)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    (excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      key ≠ v.pubkey) {member : ValidatorIndex} (named : member ∈ members.toList) :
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

private theorem sync_excluded_balance_not_lowered {f : Fork}
    {s t : BeaconState preset f} {altair : .altair ≤ f ∧ f < .pq}
    {aggregate : SyncAggregate preset}
    (ok : processSyncAggregate config checks s altair aggregate = .ok t)
    {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v)
    (excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ≠ v.pubkey)
    (read : s.balances.data[i]? = some b) :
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

private theorem UnassignedEligibleBalance.sync {f : Fork}
    {s t : BeaconState preset f} {altair : .altair ≤ f ∧ f < .pq}
    {aggregate : SyncAggregate preset}
    (held : UnassignedEligibleBalance s)
    (excluded : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH →
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ≠ v.pubkey)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    UnassignedEligibleBalance t := by
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  apply held.transfer (by rw [shape]; exact UInt64.le_refl _) (by rw [shape])
  intro i v b found _ pending read low
  obtain ⟨c, located, raised⟩ :=
    sync_excluded_balance_not_lowered ok found (excluded i v found pending) read
  exact ⟨c, located, UInt64.le_trans low raised⟩

/-- Ordered preset caps and retained compounding credentials make a validator's cap monotone. -/
private theorem withdrawalMaxEffectiveBalance_mono {f h : Fork} {v w : Validator}
    (caps : CapOrder preset)
    (forks : f ≤ h)
    (credentials : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true) :
    withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset h w := by
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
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

private theorem capped_setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator}
    (capped : ∀ w ∈ s.validators.data,
      w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f w)
    (bound : v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v)
    (ok : s.setValidatorAt i v = .ok t) :
    ∀ w ∈ t.validators.data,
      w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f w := by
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
  apply held.transfer (forward_of_slot (frame_processPendingConsolidations ok).slot)
    (congrArg (·.data) (processPendingConsolidations_kept ok).1)
  intro i v b found _ pending read low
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
  intro i v b found _ distant _ read low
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

private theorem property_of_key_provenance {f : Fork} {s : BeaconState preset f}
    (P : Validator → Prop)
    {keys : List Cryptography.Bls.BLSPubkey} (unique : PubkeysDistinct s)
    (assigned : ∀ key ∈ keys,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        P v) :
    ∀ key ∈ keys, ∀ (i : Nat) (v : Validator),
      s.validators.data[i]? = some v → v.pubkey = key →
      P v := by
  intro key member i v found equal
  obtain ⟨j, w, read, keyed, active⟩ := assigned key member
  obtain rfl := unique.index_eq found read (equal.trans keyed.symm)
  obtain rfl := Option.some.inj (found.symm.trans read)
  exact active

private theorem UnassignedEligibleBalance.sync_of_provenance {f : Fork}
    {s t : BeaconState preset f} {altair : .altair ≤ f ∧ f < .pq}
    {aggregate : SyncAggregate preset}
    (held : UnassignedEligibleBalance s) (unique : PubkeysDistinct s)
    (assigned : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    UnassignedEligibleBalance t := by
  apply held.sync (ok := ok)
  intro i v found pending key member equal
  exact property_of_key_provenance (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    unique assigned key member i v found equal.symm pending

private theorem ScheduledFree.sync {f : Fork}
    {s t : BeaconState preset f} {altair : .altair ≤ f ∧ f < .pq}
    {aggregate : SyncAggregate preset}
    (held : ScheduledFree s) (unique : PubkeysDistinct s)
    (bounded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    ScheduledFree t := by
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  have slot : t.slot = s.slot := by rw [shape]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl]) (by rw [shape])
  intro i v b found _ distant _ read low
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
      unfold setEpochParticipation
      split <;> exact held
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

/-- A validator without an exit cannot withdraw. -/
private theorem withdrawable_far_of_exit {f : Fork} {s : BeaconState preset f}
    (exits : ExitsOrdered s)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    (exit : v.exitEpoch = FAR_FUTURE_EPOCH) :
    v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
  have low := UInt64.le_iff_toNat_le.mp (exits v (Array.mem_of_getElem? found))
  rw [exit] at low
  apply UInt64.toNat_inj.mp
  have bound := v.withdrawableEpoch.toNat_lt
  change 18446744073709551615 ≤ v.withdrawableEpoch.toNat at low
  change v.withdrawableEpoch.toNat = 18446744073709551615
  omega

private theorem UnassignedEligibleBalance.withdrawals_of_provenance {f : Fork}
    {s t : BeaconState preset f} {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (held : UnassignedEligibleBalance s)
    (exits : ExitsOrdered s) (partials : AssignedPartials s)
    (same : t.validators.data = s.validators.data)
    (before : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v)
    (ok : processWithdrawals s capella payload = .ok t) : UnassignedEligibleBalance t := by
  apply held.withdrawals same capped
    (fun i v found reserved _ => by
      rcases reserved with exit | early
      · rw [withdrawable_far_of_exit exits found exit]
        exact before
      · exact early)
    (fun _ _ found pending electra entry member =>
      partials.excludes found pending electra entry member) ok

private theorem ScheduledFree.withdrawals {f : Fork}
    {s t : BeaconState preset f} {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (held : ScheduledFree s)
    (exits : ExitsOrdered s) (partials : PartialsAt True s)
    (same : t.validators.data = s.validators.data)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v)
    (ok : processWithdrawals s capella payload = .ok t) : ScheduledFree t := by
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, (frame_processWithdrawals ok).slot, UInt64.le_refl])
    same
  intro i v b found exit distant _ read low
  have member := Array.mem_of_getElem? found
  -- Without an exit the validator cannot withdraw, and the epoch is before its activation.
  have unwithdrawable : getCurrentEpoch s < v.withdrawableEpoch := by
    rw [withdrawable_far_of_exit exits found exit]
    exact UInt64.lt_of_lt_of_le
      (show getCurrentEpoch s < v.activationEpoch from UInt64.lt_iff_toNat_lt.mpr (by omega))
      (by have := v.activationEpoch.toNat_lt
          exact UInt64.le_iff_toNat_le.mpr (by change _ ≤ 18446744073709551615; omega))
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
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v) →
    ∀ v ∈ t.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset h v
  monotone : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset h w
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
    w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch ≤ v.exitEpoch ∧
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
  · intro i v w before after assigned
    obtain rfl := Option.some.inj (before.symm.trans after)
    exact ⟨assigned, UInt64.le_refl _, id⟩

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
    obtain ⟨assigned', exit, credentials⟩ := one.frozen i v w before middle assigned
    obtain ⟨assigned'', exit', credentials'⟩ := two.frozen i w z middle after assigned'
    exact ⟨assigned'', UInt64.le_trans exit' exit, credentials ∘ credentials'⟩

theorem CapStep.data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data := by rfl)
    (slot : t.slot = s.slot := by rfl)
    (cache : t.proposerLookahead = s.proposerLookahead := by rfl)
    (targets : AssignedTargets s → AssignedTargets t := by
      intro held electra entry member index named
      exact ⟨_, (held electra entry member index named).choose_spec.1,
        (held electra entry member index named).choose_spec.2⟩) :
    CapStep config s t := by
  constructor
  · simpa only [same] using (id : (∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v) → _)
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
  · intro i v w before after assigned
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨assigned, UInt64.le_refl _, id⟩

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

private theorem CapStepR.data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data := by rfl)
    (slot : t.slot = s.slot := by rfl)
    (cache : t.proposerLookahead = s.proposerLookahead := by rfl)
    (targets : getCurrentEpoch s ≤ getCurrentEpoch t →
      ∀ c, TargetsAt c s → TargetsAt c t := by
      intro forward c held electra entry member index named
      obtain ⟨v, found, assigned, active⟩ := held electra entry member index named
      exact ⟨v, found, assigned, fun reach => UInt64.le_trans (active reach) forward⟩) :
    CapStepR config s t :=
  have forward : getCurrentEpoch s ≤ getCurrentEpoch t := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  { CapStep.data same slot cache (fun held => (targets forward False held.at).old) with
    targetsAt := targets forward }

private theorem CapStep.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v w : Validator} (found : getValidatorAt s i = .ok v)
    (monotone : withdrawalMaxEffectiveBalance preset f v ≤
      withdrawalMaxEffectiveBalance preset f w)
    (bound : v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v →
      w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f w)
    (ok : s.setValidatorAt i w = .ok t)
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        (getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _; rfl)
    (retired : v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch = v.exitEpoch ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨rfl, id⟩) : CapStepR config s t := by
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
      obtain ⟨exit, credentials⟩ := frozen assigned
      exact ⟨exit ▸ assigned, UInt64.le_of_eq exit, credentials⟩
    · obtain rfl := Option.some.inj (before.symm.trans after)
      exact ⟨assigned, UInt64.le_refl _, id⟩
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

private theorem CapStep.setValidator {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v w : Validator} (found : getValidator s i = .ok v)
    (monotone : withdrawalMaxEffectiveBalance preset f v ≤
      withdrawalMaxEffectiveBalance preset f w)
    (bound : v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v →
      w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f w)
    (ok : s.setValidator i w = .ok t)
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        (getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _; rfl)
    (retired : v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch = v.exitEpoch ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨rfl, id⟩) : CapStepR config s t :=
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
    (valued : Bool) (candidate : Nat → Bool) {index amount : UInt64}
    (ok : decreaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  have growth := preKeyCharge_balance valued candidate (s := s)
    (t := s.putBalance index.toNat inside
      (Uint64.saturatingSub s.balances.data[index.toNat] amount)) rfl (UInt64.le_refl _)
      (fun _ => 0) ?_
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
    (valued : Bool) (candidate : Nat → Bool) {index amount : UInt64}
    (ok : increaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued +
      if j = index.toNat then amount.toNat else 0 := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  apply preKeyCharge_balance valued candidate (s := s)
    (t := s.putBalance index.toNat inside (s.balances.data[index.toNat] + amount)) rfl
    (UInt64.le_refl _) (fun j => if j = index.toNat then amount.toNat else 0)
  intro j
  by_cases equal : j = index.toNat
  · subst j
    simp only [BeaconState.putBalance, Array.getElem?_set, ↓reduceIte,
      Option.map_some, Option.getD_some, Array.getElem?_eq_getElem inside,
      UInt64.toNat_add, Nat.mod_eq_of_lt fits, Nat.le_refl]
  · simp only [BeaconState.putBalance, Array.getElem?_set, Ne.symm equal, equal,
      ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem preKeyCharge_increase_assigned {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) {index amount : UInt64}
    (assigned : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        (valued = true → v.activationEpoch ≤ getCurrentEpoch s))
    (ok : increaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j valued = preKeyCharge candidate s j valued := by
  obtain ⟨inside, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  intro j
  have epoch : getCurrentEpoch (s.putBalance index.toNat inside
      (s.balances.data[index.toNat] + amount)) = getCurrentEpoch s := rfl
  by_cases equal : index.toNat = j
  · subst j
    unfold preKeyCharge
    rw [epoch]
    simp only [BeaconState.putBalance]
    split
    · cases found : s.validators.data[index.toNat]? with
      | none => rfl
      | some v =>
        simp only [Option.map_some, (assigned v found).1, ↓reduceIte, Option.getD_some]
        cases valued
        · rfl
        · -- An activated key owes nothing, whatever its balance.
          have early := UInt64.not_lt.mpr ((assigned v found).2 rfl)
          simp only [early, false_and, ↓reduceIte]
    · rfl
  · unfold preKeyCharge
    rw [epoch]
    simp only [BeaconState.putBalance, Array.getElem?_set, equal, ↓reduceIte]

private theorem preKeyCharge_consolidations {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (valued : Bool) (candidate : Nat → Bool)
    (sources : TargetsAt (valued = true) s)
    (ok : processPendingConsolidations s electra = .ok t) :
    ∀ j, preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq ok
  let R := fun (a b : BeaconState preset f) =>
    a.validators.data = s.validators.data → a.slot = s.slot →
      b.validators.data = s.validators.data ∧ b.slot = s.slot ∧
        ∀ j, preKeyCharge candidate b j valued ≤ preKeyCharge candidate a j valued
  have composed := passPendingConsolidations_of R
    (fun _ same slot => ⟨same, slot, fun _ => Nat.le_refl _⟩)
    (fun one two same slot => by
      obtain ⟨middle, slot', first⟩ := one same slot
      obtain ⟨last, slot'', second⟩ := two middle slot'
      exact ⟨last, slot'', fun j => (second j).trans (first j)⟩)
    (fun entry => entry ∈ (s.pendingConsolidations electra).data.toList)
    (fun {a lowered raised entry source balance} member _ _ debit credit same slot => by
      have downRegistry := decreaseBalance_validators debit
      have upRegistry := increaseBalance_validators credit
      refine ⟨(congrArg (·.data) (upRegistry.trans downRegistry)).trans same,
        ((frame_increaseBalance credit).slot.trans (frame_decreaseBalance debit).slot).trans slot,
        ?_⟩
      have assigned : ∀ v, lowered.validators.data[entry.targetIndex.toNat]? = some v →
          v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
            (valued = true → v.activationEpoch ≤ getCurrentEpoch lowered) := by
        intro v read
        obtain ⟨w, located, active, reached⟩ := sources electra entry member entry.targetIndex
          (by simp)
        rw [downRegistry, same, located, Option.some.injEq] at read
        subst v
        refine ⟨active, fun valuedTrue => ?_⟩
        -- The target is activated by the epoch of the pass, which the balance steps keep.
        have epochSame : getCurrentEpoch lowered = getCurrentEpoch s := by
          simp only [getCurrentEpoch, (frame_decreaseBalance debit).slot, slot]
        rw [epochSame]
        exact reached valuedTrue
      intro j
      rw [preKeyCharge_increase_assigned valued candidate assigned credit j]
      exact preKeyCharge_decrease valued candidate debit j)
    (fun _ member => member) passed
  exact (composed.2 rfl rfl).2.2

/-- Record writes compare only the live reserve or its permanent assignment charge. -/
private theorem preKeyCharge_setValidatorAt {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) {i : Nat} {v w : Validator}
    (found : getValidatorAt s i = .ok v) (set : s.setValidatorAt i w = .ok t)
    (effective : w.effectiveBalance = v.effectiveBalance)
    (cap : withdrawalMaxEffectiveBalance preset f w = withdrawalMaxEffectiveBalance preset f v)
    (activation : v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch)
    (reserve : v.activationEpoch = FAR_FUTURE_EPOCH → w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      ¬ StrandedWithdrawable (getCurrentEpoch s) v →
      ¬ StrandedWithdrawable (getCurrentEpoch s) w →
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance)
    (stranded : StrandedWithdrawable (getCurrentEpoch s) v →
      StrandedWithdrawable (getCurrentEpoch s) w)
    (exit : w.exitEpoch ≤ v.exitEpoch) :
    ∀ j, preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j
  have epoch : getCurrentEpoch (s.putValidator i inside w) = getCurrentEpoch s := rfl
  unfold preKeyCharge
  rw [epoch]
  by_cases equal : j = i
  · subst j
    have read := getValidatorAt_eq_ok_iff.mp found
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, ↓reduceIte, Option.map_some, Option.getD_some, read]
    by_cases chosen : candidate i = true
    · simp only [chosen, ↓reduceIte]
      by_cases gone : StrandedWithdrawable (getCurrentEpoch s) v
      · rw [ite_eq_left (stranded gone), ite_eq_left gone]
      by_cases late : StrandedWithdrawable (getCurrentEpoch s) w
      · rw [ite_eq_left late]
        exact Nat.zero_le _
      rw [ite_eq_right gone, ite_eq_right late]
      by_cases before : v.activationEpoch = FAR_FUTURE_EPOCH
      · by_cases after : w.activationEpoch = FAR_FUTURE_EPOCH
        · simp only [before, after, ↓reduceIte, effective, cap, Nat.le_refl]
        · simp only [before, after, ↓reduceIte]
          cases valued
          · have floor := reserve before after gone late
            exact (UInt64.le_iff_toNat_le.mp floor).trans (Nat.le_max_left _ _)
          · -- An assignment keeps the funding of the key, or charges nothing.
            dsimp only
            split
            · simp only [effective, cap, Nat.le_refl]
            · exact Nat.zero_le _
      · have kept := activation before
        simp only [before, kept, ↓reduceIte]
        cases valued
        · exact Nat.le_refl _
        · -- An earlier exit only ends the charge sooner.
          dsimp only
          by_cases live : getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < w.exitEpoch
          · rw [ite_eq_left live, ite_eq_left ⟨live.1, UInt64.lt_of_lt_of_le live.2 exit⟩,
              effective, cap]
          · rw [ite_eq_right live]
            exact Nat.zero_le _
    · simp only [chosen, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm equal, ↓reduceIte, Nat.le_refl]

private theorem preKeyCharge_setAssigned {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) {i : ValidatorIndex} {v w : Validator}
    (found : getValidator s i = .ok v) (set : s.setValidator i w = .ok t)
    (before : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (after : w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (stranded : StrandedWithdrawable (getCurrentEpoch s) w ↔
      StrandedWithdrawable (getCurrentEpoch s) v)
    (activation : w.activationEpoch = v.activationEpoch)
    (activated : valued = true → v.activationEpoch ≤ getCurrentEpoch s) :
    ∀ j, preKeyCharge candidate t j valued = preKeyCharge candidate s j valued := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  intro j
  have epoch : getCurrentEpoch (s.putValidator i.toNat inside w) = getCurrentEpoch s := rfl
  unfold preKeyCharge
  rw [epoch]
  by_cases equal : i.toNat = j
  · subst j
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, read, Option.map_some, before, after, ↓reduceIte,
      Option.getD_some]
    by_cases gone : StrandedWithdrawable (getCurrentEpoch s) v
    · rw [ite_eq_left gone, ite_eq_left (stranded.mpr gone)]
    · rw [ite_eq_right gone, ite_eq_right (mt stranded.mp gone)]
      cases valued
      · rfl
      · -- An activated key owes nothing on either side.
        have early := UInt64.not_lt.mpr (activated rfl)
        simp only [activation, early, false_and, ↓reduceIte]
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, equal, ↓reduceIte]

private theorem CapStepR.exit {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) (candidate : Nat → Bool) j,
        preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨v, found, unchanged | ⟨unassigned, queued, epoch, withdrawal, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact ⟨CapStepR.refl _, id, fun _ => id, (fun _ _ _ => Nat.le_refl _), id⟩
  · have same := (exitQueue_validators_removed queue).1
    have cache : queued.proposerLookahead = s.proposerLookahead := by
      obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (CapStepR.data (s := s) (t := removeValidatorPqRegistration s i)).trans <|
        (CapStepR.data (congrArg (·.data) same) (frame_exitQueue queue).slot cache
        (by obtain ⟨_, _, rfl⟩ := exitQueue_eq queue; exact fun _ _ => id)).trans
        (CapStep.setValidator (v := v)
          (by rw [getValidator_of_validators_eq same]; exact found)
          (by exact UInt64.le_refl _) (by exact id) set
          (fun _ assigned => False.elim (assigned unassigned))
          (retired := by
            intro assigned _ _
            have later := exitQueue_lt_removed queue
            have epochSame := (frame_exitQueue queue).slot
            have bound := UInt64.le_iff_toNat_le.mp assigned
            rw [getCurrentEpoch, epochSame, ← getCurrentEpoch, unassigned] at bound
            rw [getCurrentEpoch_removeValidatorPqRegistration] at bound
            have limit := epoch.toNat_lt
            change 18446744073709551615 ≤ _ at bound
            omega)
          (frozen := fun assigned => False.elim (assigned unassigned)))
    · intro held
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
        rfl
      have middle := held.transfer (t := queued)
        (by simp only [getCurrentEpoch, (frame_exitQueue queue).slot, UInt64.le_refl])
        (congrArg (·.data) same)
        (fun _ _ b _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
      have foundAt : getValidatorAt queued i.toNat = .ok v := by
        rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]
        exact found
      rw [setValidator_eq_setValidatorAt] at set
      apply middle.setValidatorAt foundAt set
      intro pending
      refine ⟨pending, id, fun _ => ?_⟩
      obtain ⟨_, eligible, _⟩ :=
        held.reserve i.toNat v (getValidator_eq_ok_iff.mp found) (.inl unassigned) pending
      exact ⟨.inl unassigned, UInt64.le_refl _, eligible⟩
    · intro c held witness entry member
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      have queueSame : queued.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
        obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
        rfl
      obtain ⟨old, read, assigned, active⟩ := held witness entry
        (by simpa [BeaconState.putValidator, queueSame] using member)
      have epochSame : getCurrentEpoch queued = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, (frame_exitQueue queue).slot]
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
    · intro valued candidate j
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
        rfl
      have epochSame : getCurrentEpoch queued = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, (frame_exitQueue queue).slot]
      have step := preKeyCharge_setValidatorAt valued candidate
        (s := queued) (t := t) (i := i.toNat) (v := v)
        (w := { v with exitEpoch := epoch, withdrawableEpoch := withdrawal })
        (by rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]; exact found)
        (by rwa [← setValidator_eq_setValidatorAt]) rfl rfl (fun _ => rfl)
        (fun pending assigned _ _ => (assigned pending).elim)
        (fun gone => absurd gone.1 (unstranded_of_exit unassigned))
        (by rw [unassigned]; exact le_far _) j
      simpa only [preKeyCharge, same, balances, epochSame] using step
    · intro held
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
        rfl
      have middle := held.transfer (t := queued)
        (by simp only [getCurrentEpoch, (frame_exitQueue queue).slot, UInt64.le_refl])
        (congrArg (·.data) same)
        (fun _ _ b _ _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
      exact middle.setValidatorAt_kept
        (i := i.toNat) (v := v)
        (w := { v with exitEpoch := epoch, withdrawableEpoch := withdrawal })
        (by rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]; exact found)
        (by rwa [← setValidator_eq_setValidatorAt]) rfl rfl rfl (fun _ => unassigned)

private theorem CapStep.slash {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (slashable : ∀ v, getValidator s i = .ok v →
      isSlashableValidator v (getCurrentEpoch s) = true)
    (ok : slashValidator config s i whistleblower = .ok t) :
    CapStepR config s t ∧
      (UnassignedEligibleBalance s →
        (∃ w, s.validators.data[i.toNat]? = some w ∧
          w.activationEpoch ≠ FAR_FUTURE_EPOCH) → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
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
            have later := exitQueue_lt_removed queue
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
    have slashingFunded := funded.transfer (t := { marked with slashings })
      (UInt64.le_refl _) rfl (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)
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
      (fun _ future _ => (UInt64.not_le.mpr future active).elim)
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
    (funding held active).transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)), partials,
    fun held => (scheduled held).transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem preKeyCharge_add {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) {key : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} (matched : BalancesMatch s)
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s key credentials amount extras = .ok t) :
    ∀ j, preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued +
      if j = s.validators.data.size then amount.toNat else 0 := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have sizes : s.balances.data.size = s.validators.data.size := matched
  have epoch : getCurrentEpoch t = getCurrentEpoch s :=
    epoch_of_slot (addValidatorToRegistry_slot ok)
  intro j
  by_cases equal : j = s.validators.data.size
  · subst j
    have funded : (getValidatorFromDeposit preset f key credentials amount).effectiveBalance.toNat ≤
        amount.toNat := by
      change (min (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT) _).toNat ≤ amount.toNat
      rw [UInt64.toNat_min]
      apply (Nat.min_le_left _ _).trans
      exact UInt64.le_iff_toNat_le.mp (UInt64.sub_le (Base.Uint64.mod_le _ _))
    simp only [preKeyCharge, epoch, validators, balances, Array.getElem?_push,
      sizes, ↓reduceIte, Option.map_some, Option.getD_some]
    split
    · split
      · omega
      · split
        · change max
            (getValidatorFromDeposit preset f key credentials amount).effectiveBalance.toNat
            (min amount.toNat _) ≤ _
          omega
        · -- A new validator has no activation epoch.
          exact absurd rfl ‹¬_›
    · omega
  · simp only [preKeyCharge, epoch, validators, balances, Array.getElem?_push,
      sizes, equal, ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem CapStep.add {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s key credentials amount extras = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) := by
  have data := addValidatorToRegistry_validators_eq_push ok
  have partials : t.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
    unfold addValidatorToRegistry at ok
    split at ok
    · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
        pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
      rfl
    · split at ok <;> cases ok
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
      unfold addValidatorToRegistry at ok
      split at ok
      · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
          pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
        rfl
      · split at ok
        · cases ok; rfl
        · cases ok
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
  · intro i v w before after assigned
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have read : t.validators.data[i]? = some v := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    obtain rfl := Option.some.inj (read.symm.trans after)
    exact ⟨assigned, UInt64.le_refl _, id⟩
  case targetsAt =>
    have queue : t.pendingConsolidations = s.pendingConsolidations := by
      unfold addValidatorToRegistry at ok
      split at ok
      · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
          pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
        rfl
      · split at ok <;> cases ok
        rfl
    intro _ held
    exact held.transfer (.append data) forward (fun _ _ member => queue ▸ member)

private theorem preKeyCharge_deposit_growth {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) {deposit : PendingDeposit} (matched : BalancesMatch s)
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    ∀ j, ((s.balances.data[j]?.map UInt64.toNat).getD 0) ≤
        ((t.balances.data[j]?.map UInt64.toNat).getD 0) ∧
      preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued +
        (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
          ((s.balances.data[j]?.map UInt64.toNat).getD 0)) := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨index, raised⟩ | ⟨_, added⟩
  · exact fun _ => ⟨Nat.le_refl _, by simp⟩
  · have growth := preKeyCharge_increase valued candidate raised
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
  · have growth := preKeyCharge_add valued candidate matched added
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

private theorem CapStep.applyDeposit {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (ok : Consensus.applyDeposit config checks s key credentials amount signature = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (.pectra ≤ f → BalancesMatch s → ∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  rcases applyDeposit_cases ok with rfl | ⟨_, middle, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, ok⟩
  · exact ⟨CapStepR.refl _, fun _ => id, fun _ => id, (fun _ _ _ _ _ => Nat.le_refl _),
      fun _ => id⟩
  · exact ⟨CapStepR.data rfl, (fun _ held => held.transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)), fun _ => id,
      (fun _ _ _ _ _ => Nat.le_refl _),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · exact ⟨(CapStep.add added).1.trans (CapStepR.data rfl), (fun matched held =>
      ((CapStep.add (config := config) added).2.1 matched held).transfer (UInt64.le_refl _)
        rfl (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)),
      (CapStep.add (config := config) added).2.2, (fun _ matched valued candidate i => by
        have growth := preKeyCharge_add valued candidate matched added i
        exact (Nat.le_of_eq (preKeyCharge_congr valued candidate (s := middle) rfl rfl rfl i)).trans
          (by simpa only [UInt64.toNat_zero, ite_self, Nat.add_zero] using growth)),
      fun matched held => (held.add matched added).reframe (Nat.le_refl _)
        (Nat.le_refl _) rfl rfl⟩
  · obtain ⟨step, funded, partials, scheduled⟩ := CapStep.deposit ok
    exact ⟨step, funded, partials, (fun electra => absurd electra (Nat.not_le_of_lt early)),
      scheduled⟩

private theorem CapStepR.processDeposit {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (.pectra ≤ f → BalancesMatch s → ∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact ⟨(CapStepR.data (s := s)
    (t := { s with eth1DepositIndex := fun _ => next })).trans
      (CapStep.applyDeposit credited).1, (fun matched held =>
        (CapStep.applyDeposit (config := config) credited).2.1 matched
          (held.transfer (UInt64.le_refl _) rfl
            (fun _ _ b _ _ _ read low => ⟨b, read, low⟩))),
      (CapStep.applyDeposit (config := config) credited).2.2.1,
      (fun electra matched valued candidate i =>
        (CapStep.applyDeposit (config := config) credited).2.2.2.1 electra matched valued
          candidate i),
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
    unfold queueForActivation at queue
    split at queue
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at queue
      obtain ⟨_, _, rfl⟩ := queue
      exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · cases queue; exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨epoch, same, records⟩ := preserved
  have cap : withdrawalMaxEffectiveBalance preset f queued =
      withdrawalMaxEffectiveBalance preset f v := by
    simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance,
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
    refine ⟨before, fun unslashed => records.1.trans unslashed, fun exit => ?_⟩
    have unexited : v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.withdrawableEpoch := by
      rw [← records.2.1, ← records.2.2]
      exact exit
    obtain ⟨_, eligible, _⟩ :=
      held.reserve i v (getValidatorAt_eq_ok_iff.mp found) unexited before
    obtain ⟨effective, _, _, floor⟩ := queueForActivation_eligibility activation eligible queue
    exact ⟨unexited, UInt64.le_of_eq effective, floor⟩
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    obtain ⟨last, retained, _, _, scheduled⟩ := CapStepR.exit exited
    exact ⟨first.trans last, (fun activation held => retained (funded activation held)),
      fun held => scheduled (held.setValidatorAt_kept found set epoch same.1 records.1
        (fun exit => records.2.1 ▸ exit))⟩
  · cases ok
    exact ⟨first, funded, fun held => held.setValidatorAt_kept found set epoch same.1 records.1
      (fun exit => records.2.1 ▸ exit)⟩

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
    refine ⟨far, id, fun exit => ?_⟩
    obtain ⟨_, eligible, _⟩ := held.reserve i.toNat old
      (by simpa only [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff] using found)
      exit far
    exact ⟨exit, UInt64.le_refl _, eligible⟩
  · intro eligible funded held
    rw [setValidator_eq_setValidatorAt] at set
    apply held.setValidatorAt set
    intro exit _ _
    obtain ⟨balance, minimum, unslashed⟩ := funded.reserve i.toNat old
      (getValidator_eq_ok_iff.mp found) (.inl exit) far
    exact ⟨minimum eligible, fun _ => balance, unslashed⟩

private theorem CapStep.registryElectra {f : Fork} {s t : BeaconState preset f}
    {epoch : Epoch} {i : Nat}
    (ok : updateRegistryEntryElectra config epoch s i = .ok t) :
    CapStepR config s t ∧
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (UnassignedEligibleBalance s → StrandedBefore s epoch →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (valued : Bool) (candidate : Nat → Bool) j,
          preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued) ∧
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
      fun _ _ held => held.setValidatorAt_kept found set rfl rfl rfl id⟩
    · intro activation held
      apply held.setValidatorAt found set
      intro pending
      refine ⟨pending, id, fun exit => ⟨exit, UInt64.le_refl _, fun _ => ?_⟩⟩
      have queued : isEligibleForActivationQueue preset f v = true := by assumption
      simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queued
      split at queued
      · exact UInt64.le_trans activation (of_decide_eq_true queued.2)
      · exact UInt64.le_of_eq (beq_iff_eq.mp queued.2).symm
    · intro _ _ _ valued candidate
      exact preKeyCharge_setValidatorAt valued candidate found set rfl rfl (fun _ => rfl)
        (fun pending assigned _ _ => (assigned pending).elim) id (UInt64.le_refl _)
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact ⟨(CapStepR.exit exited).1, (fun _ => (CapStepR.exit exited).2.1),
      (CapStepR.exit (config := config) exited).2.2.1,
      fun _ _ _ => (CapStepR.exit (config := config) exited).2.2.2.1,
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
      refine ⟨pending, id, fun exit => ?_⟩
      obtain ⟨_, eligible, _⟩ :=
        held.reserve i v (getValidatorAt_eq_ok_iff.mp found) exit pending
      exact ⟨exit, UInt64.le_refl _, eligible⟩
    · intro held stranded finite valued candidate
      have eligible : isEligibleForActivation s v = true := by assumption
      have pending := activationEpoch_of_isEligibleForActivation eligible
      have read := getValidatorAt_eq_ok_iff.mp found
      refine preKeyCharge_setValidatorAt valued candidate found set rfl rfl
        (fun assigned => (assigned pending).elim) ?_ ?_ (UInt64.le_refl _)
      rotate_left
      · -- A stranded key exited before the assigned epoch, so it stays stranded.
        intro gone
        exact ⟨stranded i v read pending (fun far => unstranded_of_exit far gone.1),
          gone.2.1, gone.2.2⟩
      intro _ _ owing _
      -- An unassigned key is unslashed, so a key that still owes keeps its reserve.
      have unslashed := (held i v read pending).1
      apply (held.reserve i v read (reserved_of_owing pending unslashed owing) pending).2.1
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
      intro exit _ _
      obtain ⟨⟨b, read, low⟩, minimum, unslashed⟩ :=
        funded.reserve i v (getValidatorAt_eq_ok_iff.mp found) (.inl exit) pending
      have low' : v.activationEligibilityEpoch ≤ s.finalizedCheckpoint.epoch := by
        simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
        exact eligible.1
      have notFar : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH := by
        intro equal
        have strict := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt low' finite)
        rw [equal] at strict
        omega
      exact ⟨minimum notFar, fun _ => ⟨b, read, low⟩, unslashed⟩
  · cases ok; exact ⟨CapStepR.refl _, fun _ => id, fun _ => id,
      fun _ _ _ _ _ _ => Nat.le_refl _, fun _ _ => id⟩

/-- One registry entry keeps every stranded exit before the assigned activation epoch. -/
private theorem StrandedBefore.registryElectra {f : Fork} {s t : BeaconState preset f}
    {epoch : Epoch} {i : Nat} (held : StrandedBefore s epoch)
    (ok : updateRegistryEntryElectra config epoch s i = .ok t) : StrandedBefore t epoch := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, ok⟩ := ok
  have read := getValidatorAt_eq_ok_iff.mp found
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact held.setValidatorAt set (held i v read)
  split at ok
  · rename_i _ ejected
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at ok
    obtain ⟨index, named, exited⟩ := ok
    obtain ⟨u, located, unchanged | ⟨_, queued, exitEpoch, withdrawal, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok exited
    · rw [unchanged.2]; exact held
    have same := (exitQueue_validators_removed queue).1
    have position := (Base.Uint64.ofNatChecked_ok_iff.mp named).2
    have equal : u = v := by
      rw [getValidator_eq_getValidatorAt, position] at located
      exact Except.ok.inj (located.symm.trans found)
    subst u
    -- The validator that exits is active, so it has an activation epoch.
    have active : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      simp only [Bool.and_eq_true, isActiveValidator, decide_eq_true_eq] at ejected
      intro far
      have low := UInt64.le_iff_toNat_le.mp ejected.1.1
      have high := UInt64.lt_iff_toNat_lt.mp ejected.1.2
      have bound := v.exitEpoch.toNat_lt
      rw [far] at low
      change 18446744073709551615 ≤ _ at low
      omega
    have middle : StrandedBefore queued epoch := fun j w found => held j w (by
      rw [← found, same])
    rw [setValidator_eq_setValidatorAt] at set
    exact middle.setValidatorAt set (fun pending => (active pending).elim)
  split at ok
  · have set := liftAccessor_ok.mp ok
    refine held.setValidatorAt set (fun pending exited => ?_)
    have bound := epoch.toNat_lt
    have high := v.exitEpoch.toNat_lt
    apply UInt64.lt_iff_toNat_lt.mpr
    change v.exitEpoch.toNat < epoch.toNat
    rw [show epoch = FAR_FUTURE_EPOCH from pending] at bound ⊢
    have differ : v.exitEpoch.toNat ≠ 18446744073709551615 := fun equal =>
      exited (UInt64.toNat_inj.mp equal)
    change v.exitEpoch.toNat < 18446744073709551615
    omega
  · cases ok; exact held

private theorem CapStepR.registry {f : Fork} {s t : BeaconState preset f}
    (ok : processRegistryUpdates config s = .ok t) :
    CapStepR config s t ∧
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (.pectra ≤ f → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → ActivationExitOrPassed s →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (valued : Bool) (candidate : Nat → Bool) j,
          preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued) ∧
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        UnassignedEligibleBalance s → ScheduledFree s → ScheduledFree t) := by
  -- The registry entries assign this activation epoch, and stranded exits stay before it.
  let Assigned := fun (a : BeaconState preset f) => ∀ epoch,
    computeActivationExitEpoch preset (getCurrentEpoch s) = .ok epoch → StrandedBefore a epoch
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (.pectra ≤ f → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      UnassignedEligibleBalance a → Assigned a → a.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
      ∀ (valued : Bool) (candidate : Nat → Bool) j,
        preKeyCharge candidate b j valued ≤ preKeyCharge candidate a j valued) ∧
    b.finalizedCheckpoint = a.finalizedCheckpoint ∧
    (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
      UnassignedEligibleBalance a → ScheduledFree a → ScheduledFree b) ∧
    (.pectra ≤ f → Assigned a → Assigned b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => id, fun _ => id, (fun _ _ _ _ _ _ _ _ => Nat.le_refl _), rfl,
      fun _ _ _ => id, fun _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, (fun activation => two.2.1 activation ∘ one.2.1 activation),
      fun c => two.2.2.1 c ∘ one.2.2.1 c,
      (fun electra activation held assigned finite valued candidate j =>
        (two.2.2.2.1 electra activation (one.2.1 activation held)
          (one.2.2.2.2.2.2 electra assigned)
          (by rw [one.2.2.2.2.1]; exact finite) valued candidate j).trans
          (one.2.2.2.1 electra activation held assigned finite valued candidate j)),
      two.2.2.2.2.1.trans one.2.2.2.2.1,
      (fun activation finite funded held => two.2.2.2.2.2.1 activation
        finite (one.2.1 activation funded)
        (one.2.2.2.2.2.1 activation finite funded held)),
      fun electra => two.2.2.2.2.2.2 electra ∘ one.2.2.2.2.2.2 electra⟩
  suffices held : R s t by
    refine ⟨held.1, held.2.1, held.2.2.1, ?_, held.2.2.2.2.2.1⟩
    intro electra activation funded passed finite
    refine held.2.2.2.1 electra activation funded (fun epoch computed => ?_) finite
    apply StrandedBefore.of_passed passed
    apply UInt64.lt_iff_toNat_lt.mpr
    have value := (computeActivationExitEpoch_ok_iff.mp computed).2
    omega
  by_cases electra : .pectra ≤ f
  · exact processRegistryUpdates_invariant_of_electra electra (R s)
      (fun _ computed _ _ _ previous edge => trans previous
        ⟨(CapStep.registryElectra edge).1, (CapStep.registryElectra edge).2.1,
          (CapStep.registryElectra edge).2.2.1,
          (fun _ _ funded assigned => (CapStep.registryElectra edge).2.2.2.1 funded
            (assigned _ computed)),
          (frame_updateRegistryEntryElectra edge).finalized,
          (fun _ finite funded held => (CapStep.registryElectra edge).2.2.2.2
            (by rw [previous.2.2.2.2.1]; exact finite) funded held),
          fun _ assigned epoch other => by
            obtain rfl := Except.ok.inj (computed.symm.trans other)
            exact (assigned _ computed).registryElectra edge⟩)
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
          (fun _ _ _ => (CapStep.registryEntry edge).2.2),
          fun later => (electra later).elim⟩) (refl s) updated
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
        (frame_activateValidator ok).finalized, ?_, fun later => (electra later).elim⟩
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

private theorem CapStep.excess {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra i = .ok t) :
    CapStepR config s t ∧
      (UnassignedEligibleBalance s →
        (∀ v, s.validators.data[i.toNat]? = some v →
          v.activationEpoch = FAR_FUTURE_EPOCH →
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        UnassignedEligibleBalance t) ∧
      t.pendingPartialWithdrawals = s.pendingPartialWithdrawals ∧
      (∀ cutoff fund, ScheduledFree s cutoff fund →
        (∀ v, s.validators.data[i.toNat]? = some v →
          cutoff < v.activationEpoch.toNat → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        ScheduledFree t cutoff fund) := by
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
      exact (held.setBalance retained set).transfer
        (by rw [frame, lowered]; exact UInt64.le_refl _) (by rw [validators])
        (fun _ _ b _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
    · intro cutoff fund held retained
      exact (held.setBalanceAt retained set).transferAt (by rw [validators])
        (fun _ _ b _ _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
  -- Without an excess the state stays.
  · rw [run.result_of_not_lt above]
    exact ⟨CapStepR.refl _, fun held _ => held, rfl, fun _ _ held _ => held⟩

private theorem preKeyCharge_excess {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} (valued : Bool) (candidate : Nat → Bool)
    (ok : queueExcessActiveBalance s electra index = .ok t) :
    ∀ i, preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued := by
  apply preKeyCharge_notRaised valued candidate
    (congrArg (·.data) (queueExcessActiveBalance_validators ok))
    (forward_of_slot (frame_queueExcessActiveBalance ok).slot)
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

private theorem CapStep.compounding {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : switchToCompoundingValidator s electra i = .ok t)
    (unassigned : ∀ v, s.validators.data[i.toNat]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH) :
    CapStepR config s t ∧
      (UnassignedEligibleBalance s →
        (∀ v, s.validators.data[i.toNat]? = some v →
          v.activationEpoch ≠ FAR_FUTURE_EPOCH) → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ valued : Bool, (∀ v, s.validators.data[i.toNat]? = some v →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
          (valued = true → v.activationEpoch ≤ getCurrentEpoch s)) → ∀ candidate j,
        preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued) ∧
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
    · simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte,
        getMaxEffectiveBalance, hasCompoundingWithdrawalCredential,
        isCompoundingWithdrawalCredential]
      simp only [Vector.getElem_set_self, beq_self_eq_true, ↓reduceIte]
      by_cases h : (v.withdrawalCredentials[0] == COMPOUNDING_WITHDRAWAL_PREFIX[0]) = true
      · simp only [h]; exact UInt64.le_refl _
      · simp only [h]; exact order
    · intro bound
      apply UInt64.le_trans bound
      simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte,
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
  · intro valued assigned candidate j
    obtain ⟨active, reached⟩ := assigned v (getValidator_eq_ok_iff.mp found)
    have charge :=
      preKeyCharge_setAssigned valued candidate found set active active Iff.rfl rfl reached j
    exact (preKeyCharge_excess valued candidate queued j).trans (Nat.le_of_eq charge)
  · intro held active
    have foundAt := found
    rw [getValidator_eq_getValidatorAt] at foundAt
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    have forward := UInt64.le_iff_toNat_le.mp cap.forward
    refine (scheduled (getCurrentEpoch middle).toNat _
      (held.setValidatorAt_kept foundAt setAt rfl rfl rfl id) ?_).mono forward
      (Nat.succ_le_succ forward)
    intro w located future _
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, Option.some.injEq] at located
    subst w
    exact (UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr future)
      (active v (getValidator_eq_ok_iff.mp found))).elim

private theorem CapStepR.setExecutionCredentials {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator} {address : ExecutionAddress}
    (found : getValidatorAt s i = .ok v)
    (set : s.setValidatorAt i
      { v with withdrawalCredentials := executionCredentials address } = .ok t)
    (bls : v.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  have before : hasCompoundingWithdrawalCredential v = false := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, bls,
      BLS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
  have after : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials := executionCredentials address } = false := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
      executionCredentials_prefix, ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
  have cap : withdrawalMaxEffectiveBalance preset f
      { v with withdrawalCredentials := executionCredentials address } =
      withdrawalMaxEffectiveBalance preset f v := by
    simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, before, after]
  refine ⟨?_, ?_, (fun _ held => held.setValidatorAt found set (fun _ => rfl)), ?_,
    fun held => held.setValidatorAt_kept found set rfl rfl rfl id⟩
  rotate_left
  · intro held
    apply held.setValidatorAt found set
    intro pending
    refine ⟨pending, id, fun exit => ?_⟩
    obtain ⟨_, eligible, _⟩ := held.reserve i v (getValidatorAt_eq_ok_iff.mp found) exit pending
    exact ⟨exit, UInt64.le_refl _, eligible⟩
  · intro valued candidate j
    exact preKeyCharge_setValidatorAt valued candidate found set rfl cap (fun _ => rfl)
      (fun far assigned _ _ => (assigned far).elim) id (UInt64.le_refl _) j
  · apply CapStep.setValidatorAt found (UInt64.le_of_eq cap.symm) ?_ set
      (frozen := fun _ => ⟨rfl, fun compound => Bool.noConfusion (after.symm.trans compound)⟩)
    simpa only [cap] using (id : v.effectiveBalance ≤
      withdrawalMaxEffectiveBalance preset f v → _)

private theorem CapStepR.blsChange {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  exact CapStepR.setExecutionCredentials
    (by simpa only [getValidator_eq_getValidatorAt] using run.validatorOk)
    (by simpa only [setValidator_eq_setValidatorAt] using run.nextOk) run.blsPrefix

private theorem CapStep.consolidate {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (sourceAssigned : source.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (sourceActive : source.activationEpoch ≤ getCurrentEpoch s)
    (target : ∃ v, s.validators.data[targetIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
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
  have charge : ∀ (valued : Bool) candidate i, preKeyCharge candidate
      { marked with pendingConsolidations := fun _ => pending } i valued ≤
        preKeyCharge candidate s i valued := by
    intro valued candidate i
    have stay : ¬ epoch < source.activationEpoch := by
      have bound := (computeConsolidationEpochAndUpdateChurn_first churn).1
      have active := UInt64.le_iff_toNat_le.mp sourceActive
      intro less
      have low := UInt64.lt_iff_toNat_lt.mp less
      omega
    have slot : churned.slot = s.slot := (frame_computeConsolidationEpochAndUpdateChurn churn).slot
    have step := preKeyCharge_setAssigned valued candidate read set sourceAssigned sourceAssigned
      ⟨fun gone => absurd gone.1 stay, fun gone => absurd gone.1 (unstranded_of_exit far)⟩ rfl
      (fun _ => by rw [epoch_of_slot slot]; exact sourceActive) i
    have balances : churned.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    exact Nat.le_of_eq (((preKeyCharge_congr valued candidate (s := marked) rfl rfl rfl i).trans
      step).trans (preKeyCharge_congr valued candidate (congrArg (·.data) validators)
        (congrArg (·.data) balances) (epoch_of_slot slot) i))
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
      (fun _ _ b _ _ _ _ located low => ⟨b, by rw [balances]; exact located, low⟩)
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    exact (middle.setValidatorAt_kept (v := source)
      (w := { source with exitEpoch := epoch, withdrawableEpoch := withdrawal })
      (by simpa only [getValidator_eq_getValidatorAt] using read) setAt rfl rfl rfl
      (fun _ => far)).transfer
      (UInt64.le_refl _) rfl (fun _ _ b _ _ _ _ located low => ⟨b, located, low⟩)
  case funded =>
    intro held
    have balances : churned.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have middle := held.transfer forward (congrArg (·.data) validators)
      (fun _ _ b _ _ _ located low => ⟨b, by rw [balances]; exact located, low⟩)
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    have retained := middle.setValidatorAt
      (by simpa only [getValidator_eq_getValidatorAt] using read) setAt
      (fun pending => (sourceAssigned pending).elim)
    exact retained.transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ located low => ⟨b, located, low⟩)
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

private theorem CapStepR.consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, validator, switch, switched⟩ |
    ⟨_, _, _, target, accepted, queued⟩
  · exact ⟨CapStepR.refl _, id, fun _ => id, fun _ _ _ => Nat.le_refl _, id⟩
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
    exact ⟨step, (fun held => retained held assigned), partials,
      fun valued => charge valued fun v found => ⟨assigned v found, fun _ => active v found⟩,
      fun held => scheduled held active⟩
  · exact CapStep.consolidate accepted.sourceAt accepted.sourceStays
      (assigned_of_active (epoch := getCurrentEpoch s) accepted.sourceActive)
      (activationLe_of_active (e := getCurrentEpoch s) accepted.sourceActive)
      ⟨target, accepted.targetAt,
        assigned_and_le_of_active (epoch := getCurrentEpoch s) accepted.targetActive⟩ queued

private theorem CapStep.partialWithdrawal {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra i v amount owed = .ok t) :
    CapStepR config s t ∧
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s →
        (∃ w, s.validators.data[i.toNat]? = some w ∧
          w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (c → w.activationEpoch ≤ getCurrentEpoch s)) →
        PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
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
    refine ⟨?_, ?_, ?_, fun valued candidate i => Nat.le_of_eq
      (preKeyCharge_same valued candidate (congrArg (·.data) validators) balances
        (epoch_of_slot (frame_computeExitEpochAndUpdateChurn churned).slot) i), ?_⟩
    · exact CapStepR.data (by rw [validators])
        (frame_computeExitEpochAndUpdateChurn churned).slot
        (by
          obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
          rfl)
        (by
          obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
          exact fun _ _ => id)
    · intro held
      apply held.transfer forward (congrArg (·.data) validators)
      intro j w b found _ far read low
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
      intro j w b found _ far assigned read low
      exact ⟨b, by simpa [balances] using read, low⟩
  · cases ok; exact ⟨CapStepR.refl _, id, fun _ held _ => held, fun _ _ _ => Nat.le_refl _, id⟩

private theorem CapStepR.withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, v, _, accepted, withdrawn⟩
  · exact ⟨CapStepR.refl _, id, fun _ => id, fun _ _ _ => Nat.le_refl _, id⟩
  · exact CapStepR.exit exited
  · -- The requesting validator may make a request, so it is active.
    obtain ⟨step, funded, retained, charge, scheduled⟩ := CapStep.partialWithdrawal withdrawn
    exact ⟨step, funded, fun c held => retained c held ⟨v, accepted.found,
      assigned_and_reached_of_active (isActiveValidator_of_canRequest accepted.allowed)⟩,
      charge, scheduled⟩

private theorem CapStepR.voluntaryExitRequest {f : Fork} {s t : BeaconState preset f}
    {pq : .pq ≤ f} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · exact ⟨CapStepR.refl _, id, fun _ => id, fun _ _ _ => Nat.le_refl _, id⟩
  · exact CapStepR.exit exited

private theorem CapStep.depositRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨-, -, -, _, _, _, rfl⟩ := processDepositRequest_ok ok
  exact ⟨CapStepR.data rfl, fun held => held.transfer (UInt64.le_refl _) rfl
    (fun _ _ b _ _ _ read low => ⟨b, read, low⟩), fun _ => id, fun _ _ _ => Nat.le_refl _,
    fun held => held.transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem CapStep.requests {f : Fork} {s t : BeaconState preset f}
    {body : BeaconBlockBody preset f} {electra : .pectra ≤ f ∧ f < .glamsterdam}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processExecutionRequests config s body electra = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (∀ (valued : Bool) candidate i,
      preKeyCharge candidate b i valued ≤ preKeyCharge candidate a i valued) ∧
    (ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a := ⟨CapStepR.refl a, id, fun _ => id, fun _ _ _ => Nat.le_refl _, id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, two.2.1 ∘ one.2.1, fun c => two.2.2.1 c ∘ one.2.2.1 c,
      fun valued candidate i =>
        (two.2.2.2.1 valued candidate i).trans (one.2.2.2.1 valued candidate i),
      two.2.2.2.2 ∘ one.2.2.2.2⟩
  exact processExecutionRequests_step_of R refl trans
    (fun ok => CapStep.depositRequest ok)
    (fun ok => CapStepR.withdrawalRequest ok)
    (fun ok => CapStepR.consolidationRequest order ok) ok

private theorem preKeyCharge_slash {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (valued : Bool) (candidate : Nat → Bool)
    (proposers : AssignedProposers s) (activated : valued = true → ProposerActivated s)
    (slashable : ∀ v, getValidator s index = .ok v →
      isSlashableValidator v (getCurrentEpoch s) = true)
    (ok : slashValidator config s index none = .ok t) :
    ∀ i, preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued := by
  obtain ⟨run, result⟩ := slashValidator_ok ok
  -- A slashable key cannot withdraw yet, so it owes its charge before the slashing.
  have live : ¬ StrandedWithdrawable (getCurrentEpoch run.exited) run.validator := by
    intro gone
    have epochSame : getCurrentEpoch run.exited = getCurrentEpoch s := by
      rw [getCurrentEpoch, getCurrentEpoch, (frame_initiateValidatorExit run.exitedOk).slot]
    have withdrawn := gone.2.2
    rw [epochSame] at withdrawn
    have found := run.validatorOk
    obtain ⟨old, read, unchanged | ⟨far, queued, epoch, withdrawal', queue, add, written⟩⟩ :=
      initiateValidatorExit_ok run.exitedOk
    · rw [unchanged.2] at found
      obtain rfl := Except.ok.inj (read.symm.trans found)
      have alive := slashable _ read
      simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at alive
      exact UInt64.not_le.mpr alive.2 withdrawn
    · obtain ⟨inside, state⟩ := setValidator_ok written
      rw [state] at found
      simp only [getValidator, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_self,
        Except.ok.injEq] at found
      rw [← found] at withdrawn
      have later := exitQueue_lt_removed queue
      have sum := Base.Uint64.addChecked_ok_iff.mp add
      have withdrawn := UInt64.le_iff_toNat_le.mp withdrawn
      change withdrawal'.toNat ≤ _ at withdrawn
      omega
  have markCharge := preKeyCharge_setValidatorAt valued candidate
    (v := run.validator) (w := { run.validator with
      slashed := true
      withdrawableEpoch := max run.validator.withdrawableEpoch run.withdrawable })
    (by simpa only [getValidator_eq_getValidatorAt] using run.validatorOk)
    (by simpa only [setValidator_eq_setValidatorAt] using run.markedOk) rfl rfl (fun _ => rfl)
    (fun far assigned _ _ => (assigned far).elim) (fun gone => (live gone).elim)
    (UInt64.le_refl _)
  have exitedProposers := (CapStepR.exit run.exitedOk).1.proposers proposers
  have markedProposers : AssignedProposers run.marked := exitedProposers.transfer
    (.setValidator run.validatorOk run.markedOk ⟨fun _ => rfl, fun _ => rfl⟩) (fun late => ⟨late, by
      obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
      rw [marked]
      rfl⟩)
  have loweredProposers : AssignedProposers run.lowered :=
    (CapStep.decrease (config := config) run.loweredOk).proposers markedProposers
  -- With the valued charge, the proposer is activated where it is read.
  have loweredActivated : valued = true → ProposerActivated run.lowered := by
    intro valuedTrue
    have exited := ProposerActivated.ofWrites (activated valuedTrue)
      (writesRegistry_initiateValidatorExit run.exitedOk)
      (registryLifecycle_initiateValidatorExit run.exitedOk)
    have marked := ProposerActivated.ofWrites exited (writesRegistry_setValidator run.markedOk)
      (.setValidator run.validatorOk run.markedOk ⟨fun _ => rfl, fun _ => rfl⟩)
    exact ProposerActivated.ofWrites (marked.transfer
      (t := { run.marked with slashings := run.slashings }) (.of_data rfl) rfl rfl)
      (writesRegistry_decreaseBalance run.loweredOk)
      (.of_data (congrArg (·.data) (decreaseBalance_validators run.loweredOk)))
  have assigned : ∀ v, run.lowered.validators.data[run.proposer.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        (valued = true → v.activationEpoch ≤ getCurrentEpoch run.lowered) := by
    intro v read
    obtain ⟨w, named, active⟩ := loweredProposers.selected run.proposerOk
    obtain rfl := Option.some.inj (named.symm.trans read)
    refine ⟨active, fun valuedTrue => ?_⟩
    obtain ⟨u, named', _, bound⟩ := loweredActivated valuedTrue run.proposer run.proposerOk
    obtain rfl := Option.some.inj (named'.symm.trans read)
    exact bound
  have first := preKeyCharge_increase_assigned valued candidate assigned run.raisedOk
  have raisedEpoch : getCurrentEpoch run.raised = getCurrentEpoch run.lowered := by
    simp only [getCurrentEpoch, (frame_increaseBalance run.raisedOk).slot]
  have second := preKeyCharge_increase_assigned valued candidate (by
    intro v read
    obtain ⟨active, reached⟩ := assigned v (by
      simpa only [increaseBalance_validators run.raisedOk, Option.getD_none] using read)
    exact ⟨active, fun valuedTrue => by rw [raisedEpoch]; exact reached valuedTrue⟩) run.lastOk
  -- From Gloas the result also cancels payments of builders, which no charge reads.
  rw [result, run.result_writes]
  intro i
  change preKeyCharge candidate run.last i valued ≤ _
  have down := preKeyCharge_decrease valued candidate run.loweredOk i
  have markedCharge := markCharge i
  have exitedCharge := (CapStepR.exit run.exitedOk).2.2.2.1 valued candidate i
  rw [second i, first i]
  exact down.trans (markedCharge.trans exitedCharge)

private theorem CapStepR.proposerSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ valued : Bool, AssignedProposers s → (valued = true → ProposerActivated s) →
        ∀ candidate i, preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  have slashed := slashValidator_of_processProposerSlashing ok
  obtain ⟨step, retained, partials, scheduled⟩ := CapStep.slash (fun w read => by
    obtain rfl := Except.ok.inj (run.proposerOk.symm.trans read)
    exact run.slashable) slashed
  exact ⟨step, (fun held => retained held
    ⟨_, getValidator_eq_ok_iff.mp run.proposerOk, assigned_of_slashable run.slashable⟩), partials,
    (fun valued proposers activated candidate =>
      preKeyCharge_slash valued candidate proposers activated (fun w read => by
        obtain rfl := Except.ok.inj (run.proposerOk.symm.trans read)
        exact run.slashable) slashed),
    scheduled⟩

private theorem CapStep.attesterSlashing_of {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (R : BeaconState preset f → BeaconState preset f → Prop)
    (refl : ∀ a, R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (each : ∀ {a b : BeaconState preset f} {index : ValidatorIndex},
      (∀ v, getValidator a index = .ok v →
        isSlashableValidator v (getCurrentEpoch a) = true) →
      slashValidator config a index none = .ok b → R a b)
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧ R s t := by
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

private theorem CapStepR.attesterSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ valued : Bool, AssignedProposers s → (valued = true → ProposerActivated s) →
        ∀ candidate i, preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  have whole := CapStep.attesterSlashing_of
    (fun a b => CapStepR config a b ∧
      (∀ valued : Bool, AssignedProposers a → (valued = true → ProposerActivated a) →
        ∀ candidate i, preKeyCharge candidate b i valued ≤ preKeyCharge candidate a i valued) ∧
      (ScheduledFree a → ScheduledFree b) ∧ (ProposerActivated a → ProposerActivated b))
    (fun a => ⟨CapStepR.refl a, (fun _ _ _ _ _ => Nat.le_refl _), id, id⟩)
    (fun one two => ⟨one.1.trans two.1,
      fun valued proposers activated candidate i =>
        (two.2.1 valued (one.1.proposers proposers)
          (fun valuedTrue => one.2.2.2 (activated valuedTrue)) candidate i).trans
          (one.2.1 valued proposers activated candidate i),
      two.2.2.1 ∘ one.2.2.1, two.2.2.2 ∘ one.2.2.2⟩)
    (fun slashable slashed => ⟨(CapStep.slash slashable slashed).1,
      (fun valued proposers activated candidate =>
        preKeyCharge_slash valued candidate proposers activated slashable slashed),
      (CapStep.slash (config := config) slashable slashed).2.2.2,
      fun held => ProposerActivated.ofWrites held (writesRegistry_slashValidator slashed)
        (registryLifecycle_slashValidator slashed)⟩) ok
  exact ⟨whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.2.1, whole.2.2.2.2.2.1⟩

private theorem preKeyCharge_attestation {f : Fork} {s t : BeaconState preset f}
    {parentSlot : Slot} {attestation : Attestation preset f}
    (altair : .altair ≤ f) (valued : Bool) (candidate : Nat → Bool) (matched : BalancesMatch s)
    (proposers : AssignedProposers s) (activated : valued = true → ProposerActivated s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    ∀ i, preKeyCharge candidate t i valued = preKeyCharge candidate s i valued := by
  have registry := congrArg (·.data) (processAttestation_registry ok).1
  have slot := (frame_processAttestation ok).slot
  rw [processAttestation_of_altair altair] at ok
  obtain ⟨_, _, _, proposer, _, _, _, chosen, _, _, _, balances⟩ :=
    processAttestationAltair_balance ok
  apply preKeyCharge_of_live_balances valued candidate registry (epoch_of_slot slot) matched
  intro i v found live balance read
  obtain ⟨final, located, value⟩ := balances i balance read
  have different : proposer.toNat ≠ i := by
    intro equal
    rcases live with pending | ⟨valuedTrue, early⟩
    · obtain ⟨w, named, assigned⟩ := proposers.selected chosen
      rw [equal, found, Option.some.injEq] at named
      subst w
      exact assigned pending
    · obtain ⟨w, named, _, bound⟩ := activated valuedTrue proposer chosen
      rw [equal, found, Option.some.injEq] at named
      subst w
      exact UInt64.not_le.mpr early bound
  have same : final = balance := by
    apply UInt64.toNat_inj.mp
    simpa only [different, ↓reduceIte, Nat.add_zero] using value
  exact same ▸ located

private theorem preKeyCharge_sync {f : Fork} {s t : BeaconState preset f}
    {altair : .altair ≤ f ∧ f < .pq} {aggregate : SyncAggregate preset}
    (valued : Bool) (candidate : Nat → Bool) (matched : BalancesMatch s)
    (assigned : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.pubkey = key →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
          (valued = true → v.activationEpoch ≤ getCurrentEpoch s))
    (proposers : AssignedProposers s) (activated : valued = true → ProposerActivated s)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    ∀ i, preKeyCharge candidate t i valued = preKeyCharge candidate s i valued := by
  obtain ⟨_, _, members, proposer, _, _, mapped, chosen, balances⟩ :=
    processSyncAggregate_balance ok
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  apply preKeyCharge_of_live_balances valued candidate (by rw [shape]) (by rw [shape]; rfl)
    matched
  intro i v found live balance read
  obtain ⟨final, located, value⟩ := balances i balance read
  -- No signer has the key: each signer is assigned, and activated for the valued charge.
  have apart : ∀ member ∈ (members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      member.1.toNat ≠ i := by
    intro member inside
    apply sync_member_not_unassigned mapped found (fun key keyed equal => by
      obtain ⟨notFar, reached⟩ := assigned key keyed i v found equal.symm
      rcases live with pending | ⟨valuedTrue, early⟩
      · exact notFar pending
      · exact UInt64.not_le.mpr early (reached valuedTrue))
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
        rcases live with pending | ⟨valuedTrue, early⟩
        · obtain ⟨w, named, active⟩ := proposers.selected (chosen ⟨member, inside, signed⟩)
          rw [equal, found, Option.some.injEq] at named
          subst w
          exact active pending
        · obtain ⟨w, named, _, bound⟩ :=
            activated valuedTrue proposer (chosen ⟨member, inside, signed⟩)
          rw [equal, found, Option.some.injEq] at named
          subst w
          exact UInt64.not_le.mpr early bound
      simpa only [signed, ↓reduceIte, apart member inside, different, Nat.add_zero] using previous
    · simpa only [signed, Bool.false_eq_true, ↓reduceIte, apart member inside] using previous
  exact same ▸ located

private theorem CapStep.withdrawals {f : Fork} {s t : BeaconState preset f}
    {capella : .shapella ≤ f} {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (ok : processWithdrawals s capella payload = .ok t) :
    CapStepR config s t ∧ (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (ExitsOrdered s → AssignedPartials s →
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      t.validators.data = s.validators.data ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ExitsOrdered s → PartialsAt True s →
        EffectiveBalancesCapped s → ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ b.validators.data = a.validators.data ∧
    (∀ (valued : Bool) candidate i,
      preKeyCharge candidate b i valued ≤ preKeyCharge candidate a i valued)
  have applies {expected : ExpectedWithdrawals}
      (applied : applyExpectedWithdrawals s capella expected = .ok t) : R s t := by
    apply applyExpectedWithdrawals_of_updates R
      (fun a => ⟨CapStepR.refl a, fun _ => id, rfl, fun _ _ _ => Nat.le_refl _⟩)
      (fun one two => ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c,
        two.2.2.1.trans one.2.2.1,
        fun valued candidate i =>
          (two.2.2.2 valued candidate i).trans (one.2.2.2 valued candidate i)⟩)
      (fun withdrawn => by
        obtain ⟨-, ⟨named, inside, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases withdrawn
        -- A withdrawal of a builder lowers only the balance of that builder.
        · exact ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ _ => Nat.le_refl _⟩
        · rw [applyWithdrawal_eq withdrawn]
          exact ⟨CapStepR.data rfl, fun _ => id, rfl, fun valued candidate i => by
            refine (Nat.le_of_eq (preKeyCharge_congr valued candidate ?_ ?_ ?_ i)).trans
              (preKeyCharge_decrease valued candidate lowered i)
            · rw [decreaseBalance_validators lowered]
            · rfl
            · exact epoch_of_slot (frame_decreaseBalance lowered).slot.symm⟩) _
      (fun _ _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ _ => Nat.le_refl _⟩)
      (fun _ _ _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ _ => Nat.le_refl _⟩) _ _
      (fun _ electra count => ⟨CapStepR.data rfl, fun _ held => held.drop electra count, rfl,
        fun _ _ _ => Nat.le_refl _⟩)
      applied
    all_goals exact fun _ _ =>
      ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ _ => Nat.le_refl _⟩
  -- From Gloas a parent without a payload leaves the state; otherwise the expected ones apply.
  have kept : R s t := by
    unfold processWithdrawals at ok
    split at ok
    · split at ok
      · obtain ⟨expected, _, applied⟩ := bind_ok_iff.mp ok
        exact applies (liftAccessor_ok.mp applied)
      · cases ok
        exact ⟨CapStepR.refl s, fun _ => id, rfl, fun _ _ _ => Nat.le_refl _⟩
    · simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at ok
      obtain ⟨expected, _, _, _, applied⟩ := ok
      exact applies applied
  exact ⟨kept.1, kept.2.1, fun exits partials before capped held =>
    held.withdrawals_of_provenance exits partials kept.2.2.1 before capped ok,
    kept.2.2.1, kept.2.2.2, fun exits partials capped held =>
      held.withdrawals exits partials kept.2.2.1 capped ok⟩

private theorem CapStep.execution {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {body : BeaconBlockBody preset f}
    {bellatrix : .bellatrix ≤ f}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    CapStepR config s t ∧ (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (ExitsOrdered s → AssignedPartials s →
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      t.validators.data = s.validators.data ∧ t.slot = s.slot ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ExitsOrdered s → PartialsAt True s →
        EffectiveBalancesCapped s → ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ b.validators.data = a.validators.data ∧
    b.slot = a.slot ∧
    (ExitsOrdered a → AssignedPartials a →
      getCurrentEpoch a < FAR_FUTURE_EPOCH → EffectiveBalancesCapped a →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ (valued : Bool) candidate i,
      preKeyCharge candidate b i valued ≤ preKeyCharge candidate a i valued) ∧
    (ExitsOrdered a → PartialsAt True a →
      EffectiveBalancesCapped a → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => id, rfl, rfl, (fun _ _ _ _ => id),
      (fun _ _ _ => Nat.le_refl _), fun _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    refine ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c, two.2.2.1.trans one.2.2.1,
      two.2.2.2.1.trans one.2.2.2.1, ?_,
      (fun valued candidate i => (two.2.2.2.2.2.1 valued candidate i).trans
        (one.2.2.2.2.2.1 valued candidate i)), ?_⟩
    · intro exits partials before capped held
      apply two.2.2.2.2.1
      · simpa only [ExitsOrdered, one.2.2.1] using exits
      · exact (one.2.1 False partials.at).old
      · simpa only [getCurrentEpoch, one.2.2.2.1] using before
      · exact one.1.capped capped
      · exact one.2.2.2.2.1 exits partials before capped held
    · intro exits partials capped held
      apply two.2.2.2.2.2.2
      · simpa only [ExitsOrdered, one.2.2.1] using exits
      · exact one.2.1 True partials
      · exact one.1.capped capped
      · exact one.2.2.2.2.2.2 exits partials capped held
  have whole : R s t := by
    apply processBlockExecution_of_writes R (refl _) (fun one two => trans one two)
      (fun withdrawn => by
        obtain ⟨step, partials, funded, same, charge, scheduled⟩ :=
          CapStep.withdrawals withdrawn
        exact ⟨step, partials, same, (frame_processWithdrawals withdrawn).slot, funded,
          charge, scheduled⟩)
      (fun _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, rfl, (fun _ _ _ _ held =>
        held.transfer (UInt64.le_refl _) rfl (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)),
        (fun _ _ _ => Nat.le_refl _),
        fun _ _ _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩) ok
  exact ⟨whole.1, whole.2.1, whole.2.2.2.2.1, whole.2.2.1, whole.2.2.2.1,
    whole.2.2.2.2.2⟩

/-- From Gloas, the payload of the parent keeps the caps, the queues and the reserves.

It keeps the eligible balances of unassigned keys.

It does not raise the charge of the keys not yet active.

Its requests are the requests of the execution layer, which the operations ran before Gloas. -/
private theorem CapStepR.parentPayload {f : Fork} {s t : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) candidate i,
        preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (∀ (valued : Bool) candidate i,
      preKeyCharge candidate b i valued ≤ preKeyCharge candidate a i valued) ∧
    (ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a := ⟨CapStepR.refl a, id, fun _ => id, fun _ _ _ => Nat.le_refl _, id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, two.2.1 ∘ one.2.1, fun c => two.2.2.1 c ∘ one.2.2.1 c,
      fun valued candidate i =>
        (two.2.2.2.1 valued candidate i).trans (one.2.2.2.1 valued candidate i),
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
      fun held => held.transfer forward data
        (fun _ _ amount _ _ _ read low => ⟨amount, by rw [balances]; exact read, low⟩),
      fun _ held => held.transfer (.of_data data) forward (fun _ _ member => partials ▸ member),
      fun valued candidate i => Nat.le_of_eq
        (preKeyCharge_congr valued candidate data (congrArg (·.data) balances)
          (epoch_of_slot slot) i),
      fun held => held.reframe (by simp only [getCurrentEpoch, slot, Nat.le_refl])
        (by simp only [getCurrentEpoch, slot, Nat.le_refl]) data (congrArg (·.data) balances)⟩
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settledState, _, _, _, _, exited, validatorRegistrations, builderRegistrations,
      validatorRecords, builderRecords, _, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, -, requestedOk, -, rfl⟩
  · exact refl _
  · have settled := settleParentPayment_eq settledOk
    exact trans (plain (by rw [settled]) (by rw [settled]) (by rw [settled]) (by rw [settled])
        (by rw [settled]) (by rw [settled])) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => CapStep.depositRequest ok)
        depositsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => CapStepR.withdrawalRequest ok)
        withdrawalsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => CapStepR.consolidationRequest order ok)
        consolidationsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => by
        obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
        exact plain rfl rfl rfl rfl rfl rfl) buildersOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => by
        obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
        exact plain rfl rfl rfl rfl rfl rfl) exitsOk) <|
      -- At Heze the PQ registrations, and from PQ the preregistrations, write only their records.
      trans (plain (a := exited) (b := { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations
        validatorPreregistrations := validatorRecords
        builderPreregistrations := builderRecords }) rfl rfl rfl rfl rfl rfl) <|
      -- From PQ each voluntary exit request is an exit.
      trans (processParentVoluntaryExits_rel R refl trans
        (fun ok => CapStepR.voluntaryExitRequest ok) requestedOk)
        (plain rfl rfl rfl rfl rfl rfl)

private theorem CapStepR.block {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processBlock config checks engine s block = .ok t) :
    CapStepR config s t ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (ExitsOrdered s → AssignedPartials s →
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        BalancesMatch s → (f < .pq → PubkeysDistinct s) →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ valued : Bool, .pectra ≤ f → AssignedProposers s →
        BalancesMatch s → (f < .pq → PubkeysDistinct s) →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- The valued charge needs the proposer and the current sync committee activated.
        (valued = true → ProposerActivated s ∧
          ∀ altair : .altair ≤ f ∧ f < .pq,
            ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
              ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
                v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
                v.activationEpoch ≤ getCurrentEpoch s) →
        ∀ candidate i,
          preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued) ∧
      (ExitsOrdered s → PartialsAt True s →
        EffectiveBalancesCapped s → BalancesMatch s → (f < .pq → PubkeysDistinct s) →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1) →
        ScheduledFree s → ScheduledFree t) := by
  have same {a b : BeaconState preset f} (validators : b.validators = a.validators)
      (slot : b.slot = a.slot) (cache : b.proposerLookahead = a.proposerLookahead)
      (queue : b.pendingConsolidations = a.pendingConsolidations) :
      CapStepR config a b := CapStepR.data (congrArg (·.data) validators) slot cache
        (fun fwd _ held => held.transfer (.of_data (congrArg (·.data) validators)) fwd
          (fun _ _ member => queue ▸ member))
  -- From Gloas the payload of the parent may change the registry before the header.
  --
  -- So the relation keeps the lifecycle of each validator.
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧ b.slot = a.slot ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    b.currentSyncCommittee = a.currentSyncCommittee ∧ BlockFrame a b ∧ RegistryLifecycle a b ∧
    (ExitsOrdered a → AssignedPartials a →
      getCurrentEpoch a < FAR_FUTURE_EPOCH → EffectiveBalancesCapped a →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ (valued : Bool) candidate i,
      preKeyCharge candidate b i valued ≤ preKeyCharge candidate a i valued) ∧
    (ExitsOrdered a → PartialsAt True a →
      EffectiveBalancesCapped a → ScheduledFree a → ScheduledFree b) ∧
    b.proposerLookahead = a.proposerLookahead
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, rfl, fun _ => id, rfl, BlockFrame.refl a, .refl a,
      (fun _ _ _ _ => id), (fun _ _ _ => Nat.le_refl _), fun _ _ _ => id, rfl⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    obtain ⟨step, slot, partials, committee, frame, life, funded, charge, scheduled, look⟩ := one
    obtain ⟨step', slot', partials', committee', frame', life', funded', charge',
      scheduled', look'⟩ := two
    refine ⟨step.trans step', slot'.trans slot, fun c => partials' c ∘ partials c,
      committee'.trans committee, frame.trans frame', life.trans life', ?_,
      fun valued candidate i => (charge' valued candidate i).trans (charge valued candidate i), ?_,
      look'.trans look⟩
    · intro exits queue before capped held
      exact funded' (frame.exitsOrdered exits) (partials False queue.at).old
        (by simpa only [getCurrentEpoch, slot] using before) (step.capped capped)
        (funded exits queue before capped held)
    · intro exits queue capped held
      exact scheduled' (frame.exitsOrdered exits) (partials True queue)
        (step.capped capped) (scheduled exits queue capped held)
  have plain {a b : BeaconState preset f} (step : CapStepR config a b) (frame : BlockFrame a b)
      (registry : b.validators = a.validators) (slot : b.slot = a.slot)
      (balances : b.balances = a.balances)
      (partials : b.pendingPartialWithdrawals = a.pendingPartialWithdrawals)
      (committee : b.currentSyncCommittee = a.currentSyncCommittee := by rfl)
      (look : b.proposerLookahead = a.proposerLookahead := by rfl) : R a b :=
    have data := congrArg (·.data) registry
    ⟨step, slot,
      fun _ held => held.transfer (.of_data data) step.forward
        (fun _ _ member => partials ▸ member),
      committee, frame, .of_data data,
      fun _ _ _ _ held => held.transfer step.forward data
        (fun _ _ amount _ _ _ read low => ⟨amount, by rw [balances]; exact read, low⟩),
      (fun valued candidate i => Nat.le_of_eq
        (preKeyCharge_congr valued candidate data (congrArg (·.data) balances)
          (epoch_of_slot slot) i)),
      fun _ _ _ held => held.reframe (by simp only [getCurrentEpoch, slot, Nat.le_refl])
        (by simp only [getCurrentEpoch, slot, Nat.le_refl]) data
        (congrArg (·.data) balances), look⟩
  have inputLaws : BlockInputLaws config checks R := {
    refl := refl
    trans := fun one two => trans one two
    parentPayload := fun paid => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.parentPayload order paid
      exact ⟨step, (frame_processParentExecutionPayload paid).slot, partials,
        funext fun altair => processParentExecutionPayload_currentSyncCommittee altair paid,
        frame_processParentExecutionPayload paid,
        registryLifecycle_processParentExecutionPayload paid,
        fun _ _ _ _ => funded, charge, fun _ _ _ => scheduled,
        processParentExecutionPayload_proposerLookahead paid⟩
    header := fun headed => by
      have frame := frame_processBlockHeader headed
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact plain (same rfl rfl rfl rfl) frame rfl rfl rfl rfl
    execution := fun executed => by
      obtain ⟨step, partials, funded, registry, slot, charge, scheduled⟩ :=
        CapStep.execution executed
      exact ⟨step, slot, partials,
        funext fun altair => processBlockExecution_currentSyncCommittee altair executed,
        frame_processBlockExecution executed, .of_data registry, funded, charge, scheduled,
        processBlockExecution_proposerLookahead executed⟩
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
    (∀ valued : Bool, .pectra ≤ f → AssignedProposers a → BalancesMatch a →
      (valued = true → ProposerActivated a) → ∀ candidate i,
        preKeyCharge candidate b i valued ≤ preKeyCharge candidate a i valued) ∧
    (BalancesMatch a → ScheduledFree a → ScheduledFree b) ∧
    RegistryLifecycle a b ∧
    (ProposerActivated a → ProposerActivated b)
  have reflP (a) : P a a :=
    ⟨CapStepR.refl a, fun _ => id, id, fun _ => id,
      (fun _ _ _ _ _ _ _ => Nat.le_refl _), (fun _ => id), .refl _, id⟩
  have transP {a b c} (one : P a b) (two : P b c) : P a c :=
    ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c,
      two.2.2.1 ∘ one.2.2.1,
      (fun matched => two.2.2.2.1 (one.2.2.1 matched) ∘ one.2.2.2.1 matched),
      (fun valued electra proposers matched activated candidate i =>
        (two.2.2.2.2.1 valued electra (one.1.proposers proposers)
          (one.2.2.1 matched) (fun valuedTrue => one.2.2.2.2.2.2.2 (activated valuedTrue))
          candidate i).trans
          (one.2.2.2.2.1 valued electra proposers matched activated candidate i)),
      (fun matched => two.2.2.2.2.2.1 (one.2.2.1 matched) ∘ one.2.2.2.2.2.1 matched),
      one.2.2.2.2.2.2.1.trans two.2.2.2.2.2.2.1,
      two.2.2.2.2.2.2.2 ∘ one.2.2.2.2.2.2.2⟩
  have operationLaws : BlockOperationLaws config checks P := {
    refl := reflP
    trans := fun one two => transP one two
    proposerSlashing := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.proposerSlashing ok
      exact ⟨step, partials, (frame_processProposerSlashing ok).balancesMatch,
        fun _ => funded, fun valued _ proposers _ activated => charge valued proposers activated,
        fun _ => scheduled, registryLifecycle_processProposerSlashing ok,
        fun held => ProposerActivated.ofWrites held
          (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok))
          (registryLifecycle_processProposerSlashing ok)⟩
    attesterSlashing := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.attesterSlashing ok
      have writes := foldlM_slashIfSlashable_rel WritesRegistry WritesRegistry.refl
        (fun one two => one.trans two) (fun _ _ slashed => writesRegistry_slashValidator slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
      exact ⟨step, partials, (frame_processAttesterSlashing ok).balancesMatch,
        fun _ => funded, fun valued _ proposers _ activated => charge valued proposers activated,
        fun _ => scheduled, registryLifecycle_processAttesterSlashing ok,
        fun held => ProposerActivated.ofWrites held writes
          (registryLifecycle_processAttesterSlashing ok)⟩
    attestation := fun attested => ⟨same (processAttestation_registry attested).1
      (frame_processAttestation attested).slot (processAttestation_proposerLookahead attested)
      (by
        by_cases electra : .pectra ≤ f
        · exact SamePendingQueue.attestation electra attested
        · funext witness; exact (electra witness).elim),
      fun _ held => held.attestation attested,
      (frame_processAttestation attested).balancesMatch,
      (fun _ held => held.attestation attested),
      (fun valued electra proposers matched activated candidate i => Nat.le_of_eq
        (preKeyCharge_attestation (Nat.le_trans (by decide) electra)
          valued candidate matched proposers activated attested i)),
      (fun _ held => held.attestation attested),
      registryLifecycle_processAttestation attested,
      fun held => held.transfer (registryLifecycle_processAttestation attested)
        (frame_processAttestation attested).slot
        (processAttestation_proposerLookahead attested)⟩
    deposit := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.processDeposit ok
      exact ⟨step, partials, (frame_processDeposit ok).balancesMatch, funded,
        fun valued electra _ matched _ => charge electra matched valued, scheduled,
        registryLifecycle_processDeposit ok,
        fun held => ProposerActivated.ofWrites held (writesRegistry_processDeposit ok)
          (registryLifecycle_processDeposit ok)⟩
    initiateValidatorExit := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.exit ok
      exact ⟨step, partials, (frame_initiateValidatorExit ok).balancesMatch,
        fun _ => funded, fun valued _ _ _ _ => charge valued, fun _ => scheduled,
        registryLifecycle_initiateValidatorExit ok,
        fun held => ProposerActivated.ofWrites held (writesRegistry_initiateValidatorExit ok)
          (registryLifecycle_initiateValidatorExit ok)⟩
    setValidatorAt := by
      intro _ _ _ _ _ _ found set bls written
      subst written
      obtain ⟨step, funded, partials, charge, scheduled⟩ :=
        CapStepR.setExecutionCredentials found set bls
      have life : RegistryLifecycle _ _ := .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
      exact ⟨step, partials, balancesMatch_of_sameSizes (sameSizes_setValidatorAt set),
        fun _ => funded, fun valued _ _ _ _ => charge valued, fun _ => scheduled, life,
        fun held => ProposerActivated.ofWrites held (writesRegistry_setValidatorAt set) life⟩
    executionRequests := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStep.requests order ok
      exact ⟨step, partials, (frame_processExecutionRequests ok).balancesMatch,
        fun _ => funded, fun valued _ _ _ _ => charge valued, fun _ => scheduled,
        registryLifecycle_processExecutionRequests ok,
        fun held => ProposerActivated.ofWrites held (writesRegistry_processExecutionRequests ok)
          (registryLifecycle_processExecutionRequests ok)⟩ }
  let S := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b)
  obtain ⟨input, last, started, operated, synced, head, operations, tail⟩ :=
    processBlock_parts_of R P S (fun step => inputLaws.walk step)
      (fun ok => operationLaws.processOperations ok) (fun a => ⟨CapStepR.refl a, fun _ => id⟩)
      (fun ok => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
        exact ⟨same rfl rfl rfl rfl, fun _ => id⟩) ok
  obtain ⟨headStep, slot, headPartials, committee, headFrame, headLife, funded, charge,
    scheduled, look⟩ := head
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
  have toInput (assigned : ∀ altair : .altair ≤ f ∧ f < .pq,
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH) (altair : .altair ≤ f ∧ f < .pq) :
      ∀ key ∈ (input.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), input.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro key member
    rw [committee] at member
    obtain ⟨i, v, found, keyed, active⟩ := assigned altair key member
    obtain ⟨w, read, pubkey, kept⟩ := carried i v found
    exact ⟨i, w, read, pubkey.trans keyed, by rw [kept active]; exact active⟩
  have lastSlot : last.slot = s.slot := (frame_processOperations operated).slot.trans slot
  -- A key of the committee at `s` keeps, at `last`, any property of its activation epoch.
  have carryKey (Q : Epoch → Prop) (altair : .altair ≤ f ∧ f < .pq)
      (prior : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ Q v.activationEpoch) :
      ∀ key ∈ (last.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), last.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ Q v.activationEpoch := by
    intro key member
    rw [processOperations_currentSyncCommittee altair operated, committee] at member
    obtain ⟨i, v, found, keyed, assigned, bound⟩ := prior key member
    obtain ⟨u, inputFound, inputKey, inputKept⟩ := carried i v found
    obtain ⟨w, read, life⟩ := operations.2.2.2.2.2.2.1.validators i u inputFound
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
    rw [life.activationEpoch inputAssigned, activation]
    exact bound
  refine ⟨headStep.trans (operations.1.trans tail.1), fun c =>
    tail.2 c ∘ operations.2.1 c ∘ headPartials c, ?_, ?_, ?_⟩
  rotate_left
  · intro valued electra proposers matched unique assigned activated
    have inputMatched := (frame_operationsInput started).balancesMatch matched
    -- The proposer stays activated through the steps before and during the operations.
    have inputActivated : valued = true → ProposerActivated input := fun valuedTrue =>
      (activated valuedTrue).1.transfer headLife slot look
    have operatedCharge := operations.2.2.2.2.1 valued electra (headStep.proposers proposers)
      inputMatched inputActivated
    intro candidate i
    apply Nat.le_trans ?_ ((operatedCharge candidate i).trans (charge valued candidate i))
    split at synced
    · rename_i altair
      have distinct := (frame_processOperations operated).pubkeysDistinct
        ((frame_operationsInput started).pubkeysDistinct (unique altair.2))
      have lastEpoch : getCurrentEpoch last = getCurrentEpoch s := by
        simp only [getCurrentEpoch, lastSlot]
      apply Nat.le_of_eq (preKeyCharge_sync valued candidate
        (operations.2.2.1 inputMatched) ?_
        (operations.1.proposers (headStep.proposers proposers))
        (fun valuedTrue => operations.2.2.2.2.2.2.2 (inputActivated valuedTrue)) synced i)
      intro key member j v found keyed
      refine ⟨property_of_key_provenance (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH)
        distinct
        (processOperations_syncCommittee_activation_assigned _ (toInput assigned _) operated)
        key member j v found keyed, fun valuedTrue => ?_⟩
      -- With the valued charge, each signer is activated by the epoch of the block.
      have settled := carryKey (fun e => e ≤ getCurrentEpoch s) altair
        ((activated valuedTrue).2 altair)
      rw [lastEpoch]
      exact property_of_key_provenance (fun v => v.activationEpoch ≤ getCurrentEpoch s)
        distinct (fun key member => by
          obtain ⟨i, v, found, keyed, _, bound⟩ := settled key member
          exact ⟨i, v, found, keyed, bound⟩) key member j v found keyed
    · cases synced; exact Nat.le_refl _
  · intro exits partials capped matched unique bounded held
    have inputHeld := scheduled exits partials capped held
    have lastHeld := operations.2.2.2.2.2.1
      ((frame_operationsInput started).balancesMatch matched) inputHeld
    have lastBounded (altair : .altair ≤ f ∧ f < .pq) :
        ∀ key ∈ (last.currentSyncCommittee altair).value.pubkeys.toList,
          ∃ (i : Nat) (v : Validator), last.validators.data[i]? = some v ∧ v.pubkey = key ∧
            v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
            v.activationEpoch.toNat ≤ (getCurrentEpoch last).toNat + 1 := by
      have epoch : getCurrentEpoch last = getCurrentEpoch s := by
        simp only [getCurrentEpoch, lastSlot]
      rw [epoch]
      exact carryKey (fun e => e.toNat ≤ (getCurrentEpoch s).toNat + 1) altair
        (bounded altair)
    split at synced
    · rename_i altair
      exact lastHeld.sync
        ((frame_processOperations operated).pubkeysDistinct
          ((frame_operationsInput started).pubkeysDistinct (unique altair.2))) (lastBounded _)
        synced
    · cases synced; exact lastHeld
  intro exits partials finite capped matched unique assigned held
  have inputFunded := funded exits partials finite capped held
  have lastFunded := operations.2.2.2.1 (frame_operationsInput started |>.balancesMatch matched)
    inputFunded
  split at synced
  · rename_i altair
    exact lastFunded.sync_of_provenance
      ((frame_processOperations operated).pubkeysDistinct
        ((frame_operationsInput started).pubkeysDistinct (unique altair.2)))
      (processOperations_syncCommittee_activation_assigned _ (toInput assigned _) operated)
      synced
  · cases synced
    exact lastFunded

private theorem CapStep.pending {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (BalancesMatch s → ∀ (valued : Bool) (candidate : Nat → Bool) j,
        preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued +
          (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((s.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (BalancesMatch a → UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (BalancesMatch a → ∀ (valued : Bool) (candidate : Nat → Bool) j,
      ((a.balances.data[j]?.map UInt64.toNat).getD 0) ≤
          ((b.balances.data[j]?.map UInt64.toNat).getD 0) ∧
        preKeyCharge candidate b j valued ≤ preKeyCharge candidate a j valued +
          (((b.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((a.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
    (BalancesMatch a → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, id, fun _ => id, fun _ => id, fun _ _ _ _ => ⟨Nat.le_refl _, by simp⟩,
      fun _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    refine ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
      (fun matched held => two.2.2.1 (one.2.1 matched) (one.2.2.1 matched held)),
      fun c => two.2.2.2.1 c ∘ one.2.2.2.1 c, ?_,
      fun matched held => two.2.2.2.2.2 (one.2.1 matched) (one.2.2.2.2.2 matched held)⟩
    intro matched valued candidate j
    obtain ⟨first, paid⟩ := one.2.2.2.2.1 matched valued candidate j
    obtain ⟨second, paid'⟩ := two.2.2.2.2.1 (one.2.1 matched) valued candidate j
    exact ⟨first.trans second, by omega⟩
  have passed : R s t := processPendingDeposits_of R refl (fun one two => trans one two)
    (fun credited => ⟨(CapStep.deposit credited).1,
      (applyPendingDeposit_kept credited).1, (CapStep.deposit credited).2.1,
      (CapStep.deposit (config := config) credited).2.2.1,
      fun matched valued candidate =>
        preKeyCharge_deposit_growth valued candidate matched credited,
      (CapStep.deposit (config := config) credited).2.2.2⟩) (fun _ _ _ => by
      refine ⟨CapStepR.data rfl, id, ?_, fun _ => id,
        fun _ valued candidate j => ⟨Nat.le_refl _, (Nat.le_of_eq
          (preKeyCharge_congr valued candidate rfl rfl rfl j)).trans (Nat.le_add_right _ _)⟩,
        ?_⟩
      · exact fun _ held => held.transfer (UInt64.le_refl _) rfl
          (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)
      · exact fun _ held => held.transfer (UInt64.le_refl _) rfl
          (fun _ _ b _ _ _ _ read low => ⟨b, read, low⟩)) ok
  exact ⟨passed.1, passed.2.2.1,
    passed.2.2.2.1,
    fun matched valued candidate j => (passed.2.2.2.2.1 matched valued candidate j).2,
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
    (valued : Bool) (candidate : Nat → Bool) {i : Nat} {v : Validator} {balance result : Gwei}
    (found : getValidatorAt s i = .ok v) (read : getBalanceAt s i = .ok balance)
    (updated : updatedEffectiveBalance preset (withdrawalMaxEffectiveBalance preset f v)
      balance v.effectiveBalance = .ok result)
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    ∀ j, preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j
  have epoch : getCurrentEpoch (s.putValidator i inside { v with effectiveBalance := result }) =
      getCurrentEpoch s := rfl
  unfold preKeyCharge
  rw [epoch]
  by_cases equal : j = i
  · subst j
    have atIndex := getValidatorAt_eq_ok_iff.mp found
    have atBalance := getBalanceAt_eq_ok_iff.mp read
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, ↓reduceIte, Option.map_some, Option.getD_some, atIndex, atBalance]
    by_cases chosen : candidate i = true
    · simp only [chosen, ↓reduceIte]
      split
      · exact Nat.le_refl _
      split
      · exact pre_effective_le updated
      · cases valued <;> dsimp only
        · exact Nat.le_refl _
        · -- Rounding the effective balance cannot raise the funding of a key still to activate.
          split_ifs <;> first
            | exact pre_effective_le updated
            | exact Nat.zero_le _
    · simp only [chosen, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm equal, ↓reduceIte, Nat.le_refl]

private theorem CapStep.effective {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) :
    CapStepR config s t ∧
      (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (valued : Bool) (candidate : Nat → Bool) j,
        preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued) ∧
      (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        ScheduledFree s ((getCurrentEpoch s).toNat + 1) →
          ScheduledFree t ((getCurrentEpoch s).toNat + 1)) := by
  have result := processEffectiveBalanceUpdates_induction (fun t => CapStepR config s t ∧
    (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
      UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
    (∀ c, PartialsAt c s → PartialsAt c t) ∧
    (∀ (valued : Bool) (candidate : Nat → Bool) j,
      preKeyCharge candidate t j valued ≤ preKeyCharge candidate s j valued) ∧
    t.slot = s.slot ∧
    (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
      ScheduledFree s ((getCurrentEpoch s).toNat + 1) →
        ScheduledFree t ((getCurrentEpoch s).toNat + 1))) ?_
    ⟨CapStepR.refl s, fun _ _ => id, fun _ => id, fun _ _ _ => Nat.le_refl _, rfl,
      fun _ _ => id⟩ ok
  exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2.2⟩
  next =>
  intro middle i final previous ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, balance, read, next, changed, set⟩ := ok
  refine ⟨?_, ?_, (fun c held => (previous.2.2.1 c held).transfer
    (.setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩)
    (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
    (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)),
    fun valued candidate j =>
      (preKeyCharge_effective valued candidate found read changed set j).trans
        (previous.2.2.2.1 valued candidate j), ?_, ?_⟩
  · refine previous.1.trans (CapStep.setValidatorAt found ?_ ?_ set)
    · exact UInt64.le_refl _
    · intro bound
      have potential := pre_effective_le changed
      have capped := UInt64.le_iff_toNat_le.mp bound
      apply UInt64.le_iff_toNat_le.mpr
      change next.toNat ≤ (withdrawalMaxEffectiveBalance preset f v).toNat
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

private theorem epoch_schedule_step {f : Fork} {s a b : BeaconState preset f}
    {k : EpochStage} {rest : List EpochStage}
    (edge : EpochStage.Edge config checks k a b)
    (first : EpochStage.justification ∈ k :: rest →
      k :: rest = EpochStage.epochStages ∧ a = s) :
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ b = s) ∧
      (Invariant s → a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s →
        b.finalizedCheckpoint.epoch ≤ getCurrentEpoch s) := by
  constructor
  · intro remains
    have schedule := (first (List.mem_cons_of_mem k remains)).1
    simp only [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
      EpochStage.tailStages, List.cons_append, List.nil_append, List.cons.injEq] at schedule
    obtain ⟨rfl, rfl⟩ := schedule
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

private theorem preKeyCharge_epochEdge {f : Fork} {a b : BeaconState preset f} {k : EpochStage}
    (edge : EpochStage.Edge config checks k a b) (other : k ≠ .pendingDeposits)
    (electra : .pectra ≤ f) (indexable : a.RegistryIndexable)
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    (held : UnassignedEligibleBalance a) (passed : ActivationExitOrPassed a) {valued : Bool}
    (targets : TargetsAt (valued = true) a)
    (finite : a.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH)
    (candidate : Nat → Bool) :
    ∀ i, preKeyCharge candidate b i valued ≤ preKeyCharge candidate a i valued := by
  cases k
  case registry =>
    exact (CapStepR.registry edge).2.2.2.1 electra activation held passed finite valued candidate
  case effectiveBalances =>
    exact (CapStep.effective (config := config) edge).2.2.2.1 valued candidate
  case rewards =>
    exact preKeyCharge_rewardsAltair valued candidate
      (Nat.le_trans (by decide) electra) indexable held edge
  case slashings => exact preKeyCharge_slashings valued candidate edge
  case pendingDeposits => exact (other rfl).elim
  case pendingConsolidations =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact preKeyCharge_consolidations valued candidate targets edge
  all_goals
    obtain ⟨validators, balances, _, _, slot⟩ :=
      edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    exact fun i => Nat.le_of_eq
      (preKeyCharge_same valued candidate (congrArg (·.data) validators) balances
        (epoch_of_slot slot) i)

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
       · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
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
    | (split at edge
       · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
           Except.ok.injEq] at edge
         obtain ⟨_, _, rfl⟩ := edge; rfl
       · exact edge ▸ rfl)
    | (obtain ⟨_, _, rfl⟩ := EpochStage.edge_preregistrationExpiry edge; rfl)

private theorem processPendingDeposits_entries {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t) :
    ∀ (j : Nat) (v : Validator), s.validators.data[j]? = some v → t.validators.data[j]? = some v :=
  processPendingDeposits_of
    (fun a b => ∀ (j : Nat) (v : Validator),
      a.validators.data[j]? = some v → b.validators.data[j]? = some v)
    (fun _ _ _ => id) (fun one two j v found => two j v (one j v found))
    (fun credited => by
      rcases applyPendingDeposit_cases credited with rfl | ⟨_, raised⟩ | ⟨_, added⟩
      · exact fun _ _ => id
      · intro j v found
        rw [increaseBalance_validators raised]
        exact found
      · intro j v found
        have inside := (Array.getElem?_eq_some_iff.mp found).1
        rw [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push_lt inside,
          ← Array.getElem?_eq_getElem inside]
        exact found)
    (fun _ _ _ _ _ found => found) ok

/-- Each key without an activation epoch at `s`, assigned one after the epoch of `s`, is funded.

It keeps its activation reserve and a balance above its effective balance, if it has no exit. -/
private def FreshFunded {f : Fork} (s a : BeaconState preset f) : Prop :=
  ∀ (i : Nat) (u v : Validator), s.validators.data[i]? = some u →
    u.activationEpoch = FAR_FUTURE_EPOCH → a.validators.data[i]? = some v →
    v.exitEpoch = FAR_FUTURE_EPOCH → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    (getCurrentEpoch s).toNat < v.activationEpoch.toNat →
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧
      (∃ b, a.balances.data[i]? = some b ∧ v.effectiveBalance ≤ b) ∧ v.slashed = false

private theorem FreshFunded.transfer {f : Fork} {s a b : BeaconState preset f}
    (held : FreshFunded s a)
    (present : ∀ (i : Nat) (u : Validator), s.validators.data[i]? = some u →
      ∃ w, a.validators.data[i]? = some w)
    (kept : ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
      b.validators.data[j]? = some v)
    (balances : ∀ (j : Nat) (v : Validator) (x : Gwei), a.validators.data[j]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH → (getCurrentEpoch s).toNat < v.activationEpoch.toNat →
      v.slashed = false → a.balances.data[j]? = some x → v.effectiveBalance ≤ x →
      ∃ y, b.balances.data[j]? = some y ∧ v.effectiveBalance ≤ y) :
    FreshFunded s b := by
  intro i u v found unassigned located exit assigned future
  obtain ⟨w, read⟩ := present i u found
  obtain rfl : w = v := Option.some.inj ((kept i w read).symm.trans located)
  obtain ⟨minimum, ⟨x, owned, low⟩, unslashed⟩ :=
    held i u w found unassigned read exit assigned future
  exact ⟨minimum, balances i w x read exit future unslashed owned low, unslashed⟩

private theorem FreshFunded.same {f : Fork} {s a b : BeaconState preset f}
    (held : FreshFunded s a)
    (present : ∀ (i : Nat) (u : Validator), s.validators.data[i]? = some u →
      ∃ w, a.validators.data[i]? = some w)
    (validators : b.validators.data = a.validators.data)
    (balances : b.balances.data = a.balances.data) : FreshFunded s b :=
  held.transfer present (fun _ _ found => validators ▸ found)
    (fun _ _ x _ _ _ _ read low => ⟨x, balances ▸ read, low⟩)

/-- The registry updates fund each key that they activate after the epoch, from its reserve. -/
private theorem FreshFunded.registry {f : Fork} {s a b : BeaconState preset f}
    (ok : processRegistryUpdates config a = .ok b)
    (same : a.validators.data = s.validators.data)
    (funded : UnassignedEligibleBalance a)
    (reserve : ScheduledFree b (getCurrentEpoch s).toNat) : FreshFunded s b := by
  intro i u v found unassigned located exit assigned future
  obtain ⟨minimum, -, unslashed⟩ := reserve i v located exit future assigned
  have before : a.validators.data[i]? = some u := same ▸ found
  obtain ⟨w, read, lifecycle⟩ := (registryLifecycle_processRegistryUpdates ok).validators i u before
  obtain rfl : w = v := Option.some.inj (read.symm.trans located)
  obtain ⟨w', read', _, effective, _, _⟩ := (processRegistryUpdates_kept ok).1 i u before
  obtain rfl : w' = w := Option.some.inj (read'.symm.trans read)
  -- The key had no exit before the step either, since an assigned exit stays.
  have unset : u.exitEpoch = FAR_FUTURE_EPOCH := by
    by_contra exited
    exact exited ((lifecycle.exitEpoch exited).symm.trans exit)
  obtain ⟨⟨x, owned, low⟩, -, -⟩ := funded.reserve i u before (.inl unset) unassigned
  refine ⟨minimum, ⟨x, ?_, effective ▸ low⟩, unslashed⟩
  rw [processRegistryUpdates_balances ok]
  exact owned

private theorem FreshFunded.effective {f : Fork} {s a b : BeaconState preset f} {i : Nat}
    {v : Validator} {balance result : Gwei} (held : FreshFunded s a)
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (caps : ∀ v ∈ a.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v)
    (found : getValidatorAt a i = .ok v) (read : getBalanceAt a i = .ok balance)
    (scalar : updatedEffectiveBalance preset (withdrawalMaxEffectiveBalance preset f v)
      balance v.effectiveBalance = .ok result)
    (set : a.setValidatorAt i { v with effectiveBalance := result } = .ok b) :
    FreshFunded s b := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j u w origin unassigned located exit assigned future
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at located
  split at located
  · rename_i equal
    subst j
    cases located
    obtain ⟨minimum, ⟨x, owned, funded⟩, unslashed⟩ := held i u v origin unassigned
      (getValidatorAt_eq_ok_iff.mp found) exit assigned future
    have equal := Option.some.inj (owned.symm.trans (getBalanceAt_eq_ok_iff.mp read))
    subst x
    refine ⟨updatedEffectiveBalance_minimum aligned minimum (UInt64.le_trans minimum funded)
      (caps v (mem_of_getValidatorAt found)) scalar, ⟨balance, owned, ?_⟩, unslashed⟩
    rcases updatedEffectiveBalance_eq_or_le scalar with rfl | ⟨lower, _⟩
    · exact funded
    · exact lower
  · exact held j u w origin unassigned located exit assigned future

private theorem FreshFunded.effectiveUpdates {f : Fork} {s a b : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates a = .ok b)
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (caps : ∀ {h : Fork} (v : Validator),
      preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v)
    (held : FreshFunded s a) : FreshFunded s b := by
  refine processEffectiveBalanceUpdates_induction (fun t => FreshFunded s t) ?_ held ok
  intro middle i final previous ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, balance, read, next, changed, set⟩ := ok
  exact previous.effective aligned (fun v _ => caps v) found read changed set

/-- The pending deposits never lower a balance. -/
private theorem processPendingDeposits_balance_le {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) (j : Nat) (x : Gwei) (read : s.balances.data[j]? = some x) :
    ∃ y, t.balances.data[j]? = some y ∧ x ≤ y := by
  refine (processPendingDeposits_of
    (fun a b => BalancesMatch a → BalancesMatch b ∧ ∀ (j : Nat) (x : Gwei),
      a.balances.data[j]? = some x → ∃ y, b.balances.data[j]? = some y ∧ x ≤ y)
    (fun _ held => ⟨held, fun _ x read => ⟨x, read, UInt64.le_refl _⟩⟩)
    (fun one two held => ⟨(two (one held).1).1, fun j x read => by
      obtain ⟨y, middle, first⟩ := (one held).2 j x read
      obtain ⟨z, last, second⟩ := (two (one held).1).2 j y middle
      exact ⟨z, last, UInt64.le_trans first second⟩⟩)
    (fun credited held => ⟨(applyPendingDeposit_kept credited).1 held, ?_⟩)
    (fun _ _ _ held => ⟨held, fun _ x read => ⟨x, read, UInt64.le_refl _⟩⟩) ok matched).2 j x read
  rcases applyPendingDeposit_cases credited with rfl | ⟨index, raised⟩ | ⟨_, added⟩
  · exact fun _ x read => ⟨x, read, UInt64.le_refl _⟩
  · obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    intro j x read
    by_cases same : j = index.toNat
    · subst j
      have equal := Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans read)
      subst x
      refine ⟨_, by simp [BeaconState.putBalance]; rfl, ?_⟩
      apply UInt64.le_iff_toNat_le.mpr
      rw [Uint64.toNat_add_of_lt fits]
      omega
    · refine ⟨x, ?_, UInt64.le_refl _⟩
      simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm same] using read
  · intro j x read
    have inside := (Array.getElem?_eq_some_iff.mp read).1
    refine ⟨x, ?_, UInt64.le_refl _⟩
    rw [(addValidatorToRegistry_push added held).2, Array.getElem?_push_lt inside,
      ← Array.getElem?_eq_getElem inside]
    exact read

private theorem CapStep.epoch_of {f : Fork} {s t : BeaconState preset f}
    (Q : List EpochStage → BeaconState preset f → Prop)
    (start : Q EpochStage.epochStages s)
    (each : ∀ k rest a b, EpochStage.Edge config checks k a b →
      CapStepR config s a → (BalancesMatch s → BalancesMatch a) →
      (s.RegistryIndexable →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance a) →
      Q (k :: rest) a → Q rest b)
    (ok : processEpoch config checks s = .ok t) :
    CapStepR config s t ∧ (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (s.RegistryIndexable →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧ Q [] t := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (a.RegistryIndexable → b.RegistryIndexable) ∧
    (a.RegistryIndexable →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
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
          obtain ⟨validators, balances, _, _, slot⟩ :=
            edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          exact held.transfer (forward_of_slot slot) (congrArg (·.data) validators)
            (fun _ _ b _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
  have whole := (processEpoch_trace ok).induction_on
    (fun rest b => R s b ∧ Q rest b) ⟨refl s, start⟩ (by
      intro k rest a b computed held
      have edge := EpochStage.action_cases.mp computed
      exact ⟨trans held.1 (step k edge),
        each k rest a b edge held.1.1 held.1.2.1 held.1.2.2.2.2 held.2⟩)
  exact ⟨whole.1.1, whole.1.2.2.1, whole.1.2.2.2.2, whole.2⟩

/-- The rewards come before the registry updates, and those before the later balance stages. -/
private theorem epochStages_registry_order {k : EpochStage} {rest : List EpochStage}
    (schedule : (k :: rest) <:+ EpochStage.epochStages) :
    (.registry ∈ rest → k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances) ∧
      (k = .registry → .effectiveBalances ∈ rest) ∧ (k = .rewards → .registry ∈ rest) := by
  simp only [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
    EpochStage.tailStages, List.cons_append, List.nil_append, List.suffix_cons_iff,
    List.suffix_nil, List.cons.injEq, reduceCtorEq] at schedule
  repeat' rcases schedule with ⟨rfl, rfl⟩ | schedule
  all_goals decide

private theorem CapStepR.epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) :
    CapStepR config s t ∧ (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (s.RegistryIndexable →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          ScheduledFree t ((getCurrentEpoch s).toNat + 1)) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s → FreshFunded s t) := by
  classical
  let Q (rest : List EpochStage) (a : BeaconState preset f) :=
    rest <:+ EpochStage.epochStages ∧ a.slot = s.slot ∧
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ a = s) ∧
    (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      MaxEffectiveBalancesAligned preset →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
      TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
        a.RegistryIndexable ∧ a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s ∧
        ScheduledFree a ((getCurrentEpoch s).toNat +
          if EpochStage.effectiveBalances ∈ rest then 0 else 1)) ∧
    (EpochStage.registry ∈ rest → a.validators.data = s.validators.data) ∧
    (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      MaxEffectiveBalancesAligned preset →
      (∀ {h : Fork} (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
      TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
        EpochStage.registry ∉ rest → FreshFunded s a)
  have initial : Q EpochStage.epochStages s := by
    refine ⟨List.suffix_rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_, fun _ => rfl,
      fun _ _ _ _ _ _ _ _ outside => absurd (by decide) outside⟩
    intro valid _ _ _ _ _ _ held
    refine ⟨valid.registryIndexable,
      UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
        (UInt64.le_trans valid.settled (getPreviousEpoch_le s))), ?_⟩
    simpa [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages] using held
  have whole := CapStep.epoch_of Q initial (fun k rest a b edge previous matched funded state => by
    obtain ⟨schedule, slot, first, carried, unregistered, fresh⟩ := state
    have scheduleStep := epoch_schedule_step edge first
    have slotStep := edge.slot_eq
    have order := epochStages_registry_order schedule
    refine ⟨(List.suffix_cons k rest).trans schedule, slotStep.trans slot,
      scheduleStep.1, ?_, ?_, ?_⟩
    rotate_left
    · intro later
      rw [edge.validators_eq (order.1 later)]
      exact unregistered (List.mem_cons_of_mem _ later)
    · intro valid finite activation aligned caps targets unassigned held outside
      have present : ∀ (i : Nat) (u : Validator), s.validators.data[i]? = some u →
          ∃ w, a.validators.data[i]? = some w := fun i u found =>
        let ⟨w, read, _⟩ := previous.monotone i u found
        ⟨w, read⟩
      obtain ⟨indexable, checkpoint, reserve⟩ := carried valid finite activation aligned caps
        targets unassigned held
      have epochA : getCurrentEpoch a = getCurrentEpoch s := by
        simp only [getCurrentEpoch, slot]
      by_cases registered : k = .registry
      · subst k
        have input : ScheduledFree a := by
          simpa only [List.mem_cons, order.2.1 rfl, or_true, ↓reduceIte, Nat.add_zero,
            getCurrentEpoch, slot] using reserve
        have output := (CapStepR.registry edge).2.2.2.2 activation
          (UInt64.lt_of_le_of_lt checkpoint finite)
          (funded valid.registryIndexable activation aligned.1 caps valid.balancesMatch
            targets.old unassigned) input
        exact FreshFunded.registry edge (unregistered (List.mem_cons_self ..))
          (funded valid.registryIndexable activation aligned.1 caps valid.balancesMatch
            targets.old unassigned)
          (by simpa only [getCurrentEpoch, slotStep, slot] using output)
      have prior := fresh valid finite activation aligned caps targets unassigned held
        (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm registered, outside⟩)
      cases k
      case registry => exact absurd rfl registered
      case rewards => exact absurd (order.2.2 rfl) outside
      case slashings =>
        have same : b.validators = a.validators := by rw [processSlashings_frame edge]
        refine prior.transfer present (fun _ _ found => by rw [same]; exact found) ?_
        intro j v x found _ _ unslashed read low
        exact ⟨x, slashings_unslashed_balance indexable edge found unslashed read, low⟩
      case pendingDeposits =>
        simp only [EpochStage.Edge] at edge
        split at edge
        · refine prior.transfer present (processPendingDeposits_entries edge) ?_
          intro j v x _ _ _ _ read low
          obtain ⟨y, located, rose⟩ :=
            processPendingDeposits_balance_le edge (matched valid.balancesMatch) j x read
          exact ⟨y, located, UInt64.le_trans low rose⟩
        · subst b
          exact prior
      case pendingConsolidations =>
        simp only [EpochStage.Edge] at edge
        split at edge
        · rename_i electra
          have sources := previous.targetsAt True targets
          refine prior.transfer present (fun _ _ found => by
            rw [(processPendingConsolidations_kept edge).1]; exact found) ?_
          intro j v x found _ future _ read low
          have excluded (entry : PendingConsolidation)
              (member : entry ∈ (a.pendingConsolidations electra).data) :
              entry.sourceIndex.toNat ≠ j := by
            intro same
            obtain ⟨w, located, _, active⟩ := sources electra entry (by simpa using member)
              entry.sourceIndex (by simp)
            rw [same, found, Option.some.injEq] at located
            subst w
            have bound := UInt64.le_iff_toNat_le.mp (active trivial)
            rw [epochA] at bound
            omega
          obtain ⟨now, located, rose⟩ :=
            processPendingConsolidations_balanceNotLowered edge excluded x read
          exact ⟨now, located, UInt64.le_trans low rose⟩
        · subst b
          exact prior
      case effectiveBalances => exact FreshFunded.effectiveUpdates edge aligned.1 caps prior
      all_goals
        obtain ⟨validators, balances, _⟩ :=
          edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
        exact prior.same present (congrArg (·.data) validators) (congrArg (·.data) balances)
    · intro valid finite activation aligned caps targets unassigned held
      obtain ⟨indexable, checkpoint, reserve⟩ := carried valid finite activation aligned caps
        targets unassigned held
      have checkpointStep := scheduleStep.2 valid checkpoint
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
              reduceCtorEq, false_and, false_or, true_and, or_false] at schedule
            obtain rfl := schedule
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
              reduceCtorEq] at schedule
            rcases schedule with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
              h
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
    exact (whole.2.2.2.2.2.2.1 valid finite activation aligned caps targets unassigned
      held).2.2, fun valid finite activation aligned caps targets unassigned held =>
    whole.2.2.2.2.2.2.2.2 valid finite activation aligned caps targets unassigned held
      (by simp)⟩

private theorem CapStepR.slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) :
    CapStepR config s t ∧ (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (s.RegistryIndexable →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          ScheduledFree t) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          ScheduledFree t ((getCurrentEpoch s).toNat + 1) ((getCurrentEpoch s).toNat + 1)) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s → FreshFunded s t) := by
  have later := (runKept_advanceSlot ok).later
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cache := run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at cache advance
  have cachedInvariant := (frame_processSlot cache).invariant
  obtain ⟨boundary, advance⟩ | ⟨_, unchanged⟩ := epochIfLast_cases advance
  · obtain ⟨step, partials, funded, scheduled, fresh⟩ := CapStepR.epoch advance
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
      targetsAt := ?_ }, ?_, ?_, ?_, ?_, ?_⟩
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
      have : getCurrentEpoch run.epoched = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, same]
      exact (funded indexable activation aligned caps matched targets held).transfer
        (UInt64.le_trans (UInt64.le_of_eq this) later) rfl
        (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)
    · intro valid finite activation aligned caps targets unassigned held
      have reserve := scheduled (cachedInvariant valid) finite activation aligned caps
        targets unassigned held
      have epochs := nextSlot_epoch_of_boundary run.next_toNat boundary
      exact reserve.reframe (by simpa only [getCurrentEpoch_toNat] using Nat.le_of_eq epochs.symm)
        (by simp only [getCurrentEpoch_toNat, same]; omega) rfl rfl
    · intro valid finite activation aligned caps targets unassigned held
      have reserve := scheduled (cachedInvariant valid) finite activation aligned caps
        targets unassigned held
      have epoch : (getCurrentEpoch run.epoched).toNat = (getCurrentEpoch s).toNat := by
        simp only [getCurrentEpoch_toNat, same]
      exact (reserve.carry rfl rfl).mono (Nat.le_refl _) (Nat.le_of_eq (by rw [epoch]))
    · intro valid finite activation aligned caps targets unassigned held
      exact fresh (cachedInvariant valid) finite activation aligned caps targets unassigned held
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
      fun _ _ _ _ _ _ held => held.transfer later rfl
        (fun _ _ b _ _ _ read low => ⟨b, read, low⟩),
      fun _ _ _ _ _ _ _ held => held.transfer later rfl
        (fun _ _ b _ _ _ _ read low => ⟨b, read, low⟩),
      fun _ _ _ _ _ _ _ held => (held.carry rfl rfl).mono (Nat.le_succ _) (Nat.le_refl _),
      fun _ _ _ _ _ _ _ _ _ _ _ found unassigned located _ assigned =>
        absurd ((Option.some.inj (found.symm.trans located)) ▸ unassigned) assigned⟩

private theorem CapStep.carry {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (same : t.validators.data = s.validators.data)
    (caps : CapOrder preset)
    (forks : f ≤ h) (slot : t.slot = s.slot := by rfl)
    (proposers : AssignedProposers s → AssignedProposers t := by
      intro _
      unfold AssignedProposers
      intro fulu
      have impossible := fulu
      simp +decide at impossible)
    (targets : ∀ c, TargetsAt c s → TargetsAt c t := by
      intro c held
      unfold TargetsAt
      intro electra entry member
      first
      | (have impossible := electra; simp +decide at impossible)
      | simp [carryFields] at member) : CapStepR config s t where
  capped capped v member := UInt64.le_trans (capped v (same ▸ member))
    (withdrawalMaxEffectiveBalance_mono caps forks id)
  monotone _i v found := ⟨v, same ▸ found,
    withdrawalMaxEffectiveBalance_mono caps forks id⟩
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
  frozen i v w before after assigned := by
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨assigned, UInt64.le_refl _, id⟩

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
      refine ⟨(held i.toNat v before pending).1, fun _ => ?_⟩
      exact ⟨⟨0, by simp [BeaconState.putValidator, BeaconState.putBalance], UInt64.le_refl _⟩,
        fun impossible => (impossible rfl).elim⟩
    · rename_i different
      obtain ⟨unslashed, reserve⟩ := held j w located pending
      refine ⟨unslashed, fun exit => ?_⟩
      obtain ⟨⟨b, read, low⟩, eligible⟩ := reserve exit
      refine ⟨⟨b, ?_, low⟩, eligible⟩
      simpa [BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, different] using read
  · obtain ⟨_, rfl⟩ := setValidator_ok validator
    rfl

/-- Queueing a waiting key leaves each assigned key, with its record and balance, as it was. -/
private theorem queuePreActivation_assigned {a b : BeaconState preset .pectra}
    {index : ValidatorIndex}
    (pending : ∀ v, a.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH)
    (ok : queuePreActivation a (by decide) index = .ok b) :
    b.slot = a.slot ∧ b.validators.data.size = a.validators.data.size ∧
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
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
private theorem queuePreActivation_fold_assigned (a b : BeaconState preset .pectra)
    (ok : (preActivationIndices a).foldlM
      (fun s i => queuePreActivation s (by decide) i) a = .ok b) :
    b.slot = a.slot ∧ b.validators.data.size = a.validators.data.size ∧
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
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

private theorem ScheduledFree.preActivation {a b : BeaconState preset .pectra}
    {cutoff fund : Nat} (held : ScheduledFree a cutoff fund)
    (size : b.validators.data.size = a.validators.data.size)
    (kept : ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
      ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
        (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
          w = v ∧ b.balances.data[j]? = a.balances.data[j]?)) :
    ScheduledFree b cutoff fund := by
  intro j w located exit future assigned
  have outside : j < a.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp located).1
    omega
  have read : a.validators.data[j]? = some a.validators.data[j] :=
    Array.getElem?_eq_some_iff.mpr ⟨outside, rfl⟩
  obtain ⟨u, locatedU, epoch, keep⟩ := kept j _ read
  obtain rfl := Option.some.inj (located.symm.trans locatedU)
  obtain ⟨same, balances⟩ := keep (epoch ▸ assigned)
  obtain ⟨minimum, funding, unslashed⟩ :=
    held j _ read (same ▸ exit) (epoch ▸ future) (epoch ▸ assigned)
  subst same
  refine ⟨minimum, fun distant => ?_, unslashed⟩
  obtain ⟨balance, located, low⟩ := funding distant
  exact ⟨balance, by rw [balances]; exact located, low⟩

private theorem ScheduledFree.compoundingExcess {config : Config}
    {a b : BeaconState preset .pectra}
    {index : Nat} {cutoff fund : Nat} (held : ScheduledFree a cutoff fund)
    (bound : ∀ v ∈ a.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE)
    (ok : queueCompoundingExcess a (by decide) index = .ok b) :
    ScheduledFree b cutoff fund ∧ ∀ v ∈ b.validators.data,
      v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
  unfold queueCompoundingExcess at ok
  split at ok
  · split at ok
    · have excess := liftAccessor_ok.mp ok
      exact ⟨(CapStep.excess (config := config) excess).2.2.2 cutoff fund held
          (fun v found _ _ => bound v (Array.mem_of_getElem? found)),
        fun w member => bound w
          (by rw [queueExcessActiveBalance_validators excess] at member; exact member)⟩
    · cases ok; exact ⟨held, bound⟩
  · cases ok; exact ⟨held, bound⟩

/-- From Electra, two validators with the same credentials have the same cap. -/
private theorem withdrawalMaxEffectiveBalance_eq_of_electra {f h : Fork} {v w : Validator}
    (early : .pectra ≤ f) (late : .pectra ≤ h)
    (same : w.withdrawalCredentials = v.withdrawalCredentials) :
    withdrawalMaxEffectiveBalance preset h w = withdrawalMaxEffectiveBalance preset f v := by
  simp only [withdrawalMaxEffectiveBalance, early, late, ↓reduceIte]
  unfold getMaxEffectiveBalance hasCompoundingWithdrawalCredential
  rw [same]

/-- The upgrade to PQ only lowers an exit, and keeps the epochs that have passed.

It keeps the activation eligibility epoch.

It never unsets an exit.

It keeps the withdrawable epoch of a slashed validator. -/
theorem PqMigrated.epochs {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {v w : Validator} (holds : PqMigrated config pre index v w) :
    w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
      w.exitEpoch ≤ v.exitEpoch ∧
      (w.exitEpoch = FAR_FUTURE_EPOCH → v.exitEpoch = FAR_FUTURE_EPOCH) ∧
      (v.exitEpoch ≤ getCurrentEpoch pre → w.exitEpoch = v.exitEpoch) ∧
      (v.slashed = true → w.withdrawableEpoch = v.withdrawableEpoch) ∧
      (v.withdrawableEpoch ≤ getCurrentEpoch pre →
        w.withdrawableEpoch = v.withdrawableEpoch) := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact ⟨rfl, UInt64.le_refl _, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨fits, rfl⟩ := holds
    refine ⟨rfl, ?_, ?_, ?_, fun slashed => by simp [slashed], ?_⟩
    · simp only [UInt64.le_iff_toNat_le, UInt64.toNat_min]
      omega
    · intro far
      have value := congrArg UInt64.toNat far
      have bound := v.exitEpoch.toNat_lt
      simp only [UInt64.toNat_min] at value
      apply UInt64.toNat_inj.mp
      change _ = 18446744073709551615 at value
      change v.exitEpoch.toNat = 18446744073709551615
      omega
    · intro passed
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_min]
      rw [UInt64.le_iff_toNat_le] at passed
      omega
    · intro passed
      rw [UInt64.le_iff_toNat_le] at passed
      cases slashed : v.slashed
      · have sum := Base.Uint64.toNat_add_of_lt (fits (by simp [slashed]))
        apply UInt64.toNat_inj.mp
        simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min, sum]
        omega
      · simp

/-- The upgrade to PQ keeps the balances. -/
private theorem upgradeToPq_balances {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    after.balances.data = pre.balances.data := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-- The upgrade to PQ is a cap step: it keeps the caps, the activations and the passed epochs.

It keeps the queued partials assigned.

The reserves after it count only validators with no exit before it. -/
private theorem CapStepR.toPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    CapStepR config pre after ∧ (∀ c, PartialsAt c pre → PartialsAt c after) ∧
      (UnassignedEligibleBalance pre → UnassignedEligibleBalance after) ∧
      (ScheduledFree pre → ScheduledFree after) := by
  have size := upgradeToPq_validators_size computed
  have balances := upgradeToPq_balances computed
  -- Each validator after it is the migrated validator at its position before it.
  have migrate : ∀ (i : Nat) (v w : Validator), pre.validators.data[i]? = some v →
      after.validators.data[i]? = some w → PqMigrated config pre i.toUInt64 v w := by
    intro i v w before found
    obtain ⟨migrated, found', holds⟩ := upgradeToPq_validator computed before
    rw [found', Option.some.injEq] at found
    subst found
    exact holds
  have back : ∀ (i : Nat) (w : Validator), after.validators.data[i]? = some w →
      ∃ v, pre.validators.data[i]? = some v ∧ PqMigrated config pre i.toUInt64 v w := by
    intro i w found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have before := Array.getElem?_eq_getElem (size ▸ inside)
    exact ⟨_, before, migrate i _ w before found⟩
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  refine ⟨{
    capped := ?_
    monotone := ?_
    forward := UInt64.le_refl _
    forks := by decide
    proposers := ?_
    targetsAt := ?_
    retired := ?_
    withdrawal := ?_
    appended := ?_
    frozen := ?_ }, ?_, ?_, ?_⟩
  · intro capped w member
    obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    obtain ⟨v, before, holds⟩ := back i _ (Array.getElem?_eq_getElem inside)
    rw [holds.kept.2.1, withdrawalMaxEffectiveBalance_eq_of_electra (f := .hegota)
      (by decide) (by decide) holds.kept.2.2]
    exact capped v (Array.mem_of_getElem? before)
  · intro i v before
    obtain ⟨w, found, holds⟩ := upgradeToPq_validator computed before
    exact ⟨w, found, UInt64.le_of_eq (withdrawalMaxEffectiveBalance_eq_of_electra
      (by decide) (by decide) holds.kept.2.2).symm⟩
  · intro held fulu i member
    obtain ⟨v, before, assigned⟩ := held (by decide) i member
    obtain ⟨w, found, holds⟩ := upgradeToPq_validator computed before
    exact ⟨w, found, by rw [holds.activationEpoch]; exact assigned⟩
  · intro i v w before found exited unslashed withdrawn
    have holds := migrate i v w before found
    exact ⟨holds.kept.1.trans unslashed, (PqMigrated.epochs holds).2.2.2.1 exited,
      (PqMigrated.epochs holds).2.2.2.2.2 withdrawn⟩
  · intro i v w before found
    have holds := migrate i v w before found
    exact ⟨fun slashed assigned => ⟨holds.kept.1.trans slashed, holds.exitEpoch_ne assigned,
        (PqMigrated.epochs holds).2.2.2.2.1 slashed⟩,
      fun _ unslashed slashed =>
        Bool.noConfusion (unslashed.symm.trans (holds.kept.1.symm.trans slashed))⟩
  · intro _ j w outside found _
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    omega
  · intro i v w before found assigned
    have holds := migrate i v w before found
    refine ⟨holds.exitEpoch_ne assigned, (PqMigrated.epochs holds).2.1, fun compound => ?_⟩
    rw [← compound, hasCompoundingWithdrawalCredential, hasCompoundingWithdrawalCredential,
      holds.kept.2.2]
  · intro c held electra entry member index named
    obtain ⟨v, before, assigned, reached⟩ := held (by decide) entry member index named
    obtain ⟨w, found, holds⟩ := upgradeToPq_validator computed before
    exact ⟨w, found, by rw [holds.activationEpoch]; exact assigned,
      fun reach => by rw [holds.activationEpoch]; exact reached reach⟩
  · intro c held electra entry member
    obtain ⟨v, before, assigned, reached⟩ := held (by decide) entry member
    obtain ⟨w, found, holds⟩ := upgradeToPq_validator computed before
    exact ⟨w, found, by rw [holds.activationEpoch]; exact assigned,
      fun reach => by rw [holds.activationEpoch]; exact reached reach⟩
  · intro held i w found pending
    obtain ⟨v, before, holds⟩ := back i w found
    obtain ⟨unslashed, reserve⟩ := held i v before (holds.activationEpoch.symm.trans pending)
    refine ⟨holds.kept.1.trans unslashed, fun reserved => ?_⟩
    -- The upgrade only lowers exits and withdrawable epochs, so the reserve held before it.
    have unexited : v.exitEpoch = FAR_FUTURE_EPOCH ∨
        getCurrentEpoch pre < v.withdrawableEpoch := by
      rcases reserved with far | early
      · exact .inl ((PqMigrated.epochs holds).2.2.1 far)
      · refine .inr (UInt64.lt_iff_toNat_lt.mpr ?_)
        have lower := (PqMigrated.withdrawableEpoch_le holds).1
        have below := UInt64.lt_iff_toNat_lt.mp early
        exact Nat.lt_of_lt_of_le below lower
    obtain ⟨⟨b, located, low⟩, eligible⟩ := reserve unexited
    refine ⟨⟨b, by rw [balances]; exact located, by rw [holds.kept.2.1]; exact low⟩,
      fun named => ?_⟩
    rw [holds.kept.2.1]
    exact eligible (by rw [← (PqMigrated.epochs holds).1]; exact named)
  · intro held i w found far future assigned
    obtain ⟨v, before, holds⟩ := back i w found
    obtain ⟨minimum, funding, unslashed⟩ := held i v before ((PqMigrated.epochs holds).2.2.1 far)
      (by rw [← holds.activationEpoch]; exact future)
      (by rw [← holds.activationEpoch]; exact assigned)
    refine ⟨by rw [holds.kept.2.1]; exact minimum, fun distant => ?_,
      holds.kept.1.trans unslashed⟩
    obtain ⟨b, located, low⟩ := funding (by rw [← holds.activationEpoch]; exact distant)
    exact ⟨b, by rw [balances]; exact located, by rw [holds.kept.2.1]; exact low⟩

/-- The upgrade to PQ is a cap step. -/
theorem CapStep.upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    CapStep config pre after :=
  (CapStepR.toPq computed).1.toCapStep

private theorem CapStepR.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (ok : upgradeNext config checks s = .ok t) :
    CapStepR config s.state t.val.state ∧
      (∀ c, PartialsAt c s.state → PartialsAt c t.val.state) ∧
      ((∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.val.state) ∧
      ((.pectra ≤ t.val.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        ScheduledFree s.state → ScheduledFree t.val.state) ∧
      (t.val.fork < .pq → ∀ cutoff fund, (.pectra ≤ t.val.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        ScheduledFree s.state cutoff fund → ScheduledFree t.val.state cutoff fund) := by
  have frame := upgradeFrame_upgradeNext ok
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact ⟨CapStep.carry (upgradeToAltair_spec upgraded).1
      caps (by change Fork.phase0 ≤ .altair; decide) frame.slot,
      fun _ _ impossible => (by decide : ¬ Fork.pectra ≤ .altair) impossible |>.elim,
      fun _ held => held.transfer (forward_of_slot (show _ = state.slot from frame.slot))
        (upgradeToAltair_spec upgraded).1 (fun _ _ b _ _ _ read low => ⟨b, by
          rw [(upgradeToAltair_spec upgraded).2.1]; exact read, low⟩),
      fun _ held => held.reframe
        (by
          change (getCurrentEpoch state).toNat ≤ (getCurrentEpoch _).toNat
          rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot])
        (by
          change (getCurrentEpoch state).toNat ≤ (getCurrentEpoch _).toNat
          rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot])
        (upgradeToAltair_spec upgraded).1
        (upgradeToAltair_spec upgraded).2.1,
      fun _ _ _ _ held => held.carry (upgradeToAltair_spec upgraded).1
        (upgradeToAltair_spec upgraded).2.1⟩
  · subst ok
    exact ⟨CapStep.carry rfl caps (by change Fork.altair ≤ .bellatrix; decide),
      fun _ _ impossible => (by decide : ¬ Fork.pectra ≤ .bellatrix) impossible |>.elim,
      (fun _ held => held.transfer (UInt64.le_refl _) rfl
        (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl,
      fun _ _ _ _ held => held⟩
  · subst ok
    exact ⟨CapStep.carry rfl caps (by change Fork.bellatrix ≤ .shapella; decide),
      fun _ _ impossible => (by decide : ¬ Fork.pectra ≤ .shapella) impossible |>.elim,
      (fun _ held => held.transfer (UInt64.le_refl _) rfl
        (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl,
      fun _ _ _ _ held => held⟩
  · subst ok
    exact ⟨CapStep.carry rfl caps (by change Fork.shapella ≤ .dencun; decide),
      fun _ _ impossible => (by decide : ¬ Fork.pectra ≤ .dencun) impossible |>.elim,
      (fun _ held => held.transfer (UInt64.le_refl _) rfl
        (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl,
      fun _ _ _ _ held => held⟩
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
        unfold queueCompoundingExcess at computed
        split at computed
        · split at computed
          · have excess := liftAccessor_ok.mp computed
            exact ⟨(CapStep.excess excess).1,
              fun bound w member => bound w
                (by rw [queueExcessActiveBalance_validators excess] at member; exact member),
              (fun bound held => (CapStep.excess (config := config) excess).2.1 held
                (fun v found _ => bound v (Array.mem_of_getElem? found))),
              (CapStep.excess (config := config) excess).2.2.1⟩
          · cases computed; exact ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩
        · cases computed; exact ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩))
      ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩ compounded
    have general := fun (cutoff fund : Nat)
        (cappedAll : .pectra ≤ Fork.pectra → ∀ v ∈ state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset .dencun v)
        (held : ScheduledFree state cutoff fund) =>
      have bound : ∀ v ∈ state.validators.data,
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := fun v member =>
        UInt64.le_trans (cappedAll (by decide) v member) (by
          simpa [withdrawalMaxEffectiveBalance, show ¬ Fork.pectra ≤ .dencun by decide]
            using caps.activation)
      have kept := queuePreActivation_fold_assigned _ _ queued
      have waiting := ScheduledFree.preActivation (held.carry rfl rfl) kept.2.1 kept.2.2
      (foldlM_ok_invariant (fun b => ScheduledFree b cutoff fund ∧
        ∀ v ∈ b.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE)
        (fun _ _ _ previous computed =>
          ScheduledFree.compoundingExcess (config := config) previous.1 previous.2
            computed)
        ⟨waiting, queuedStep.2.1 bound⟩ compounded).1
    refine ⟨(CapStep.carry (s := state) (by rfl)
      caps (by decide) (by rfl)
      (by intro _ fulu; exact (by decide : ¬ Fork.fusaka ≤ .pectra) fulu |>.elim)
      (by intro _ _ electra entry member
          simp [carryFields, show ¬ Fork.pectra ≤ .dencun by decide] at member)).trans
        (queuedStep.1.trans compoundedStep.1), ?_, ?_,
        ?_, fun _ => general⟩
    · intro _ _ electra entry member
      rw [compoundedStep.2.2.2, queuedStep.2.2.2] at member
      simp [carryFields, show ¬ Fork.pectra ≤ .dencun by decide] at member
    · intro capped held
      have bound : ∀ v ∈ state.validators.data,
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
        intro v member
        exact UInt64.le_trans (capped v member) (by
          simpa [withdrawalMaxEffectiveBalance, show ¬ Fork.pectra ≤ .dencun by decide]
            using caps.activation)
      exact compoundedStep.2.2.1 (queuedStep.2.1 bound)
        (queuedStep.2.2.1 bound (held.transfer (UInt64.le_refl _) rfl
          (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)))
    · intro cappedAll held
      refine (general _ _ cappedAll held).mono (Nat.le_of_eq ?_)
        (Nat.succ_le_succ (Nat.le_of_eq ?_)) <;>
      · change (getCurrentEpoch state).toNat = (getCurrentEpoch _).toNat
        rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    refine ⟨CapStep.carry (upgradeToFulu_spec upgraded).1
      caps (by change Fork.pectra ≤ .fusaka; decide) frame.slot
      (fun _ => ?_) (fun _ held => ?_), ?_, fun _ held =>
        held.transfer (forward_of_slot (show _ = state.slot from frame.slot))
          (upgradeToFulu_spec upgraded).1 (fun _ _ b _ _ _ read low => ⟨b, by
            rw [(upgradeToFulu_spec upgraded).2.1]; exact read, low⟩),
        fun _ held => held.transfer
          (by rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
              exact UInt64.le_refl _)
          (upgradeToFulu_spec upgraded).1
          (fun _ _ b _ _ _ _ read low => ⟨b, by
            rw [(upgradeToFulu_spec upgraded).2.1]; exact read, low⟩),
        fun _ _ _ _ held => held.carry (upgradeToFulu_spec upgraded).1
          (upgradeToFulu_spec upgraded).2.1⟩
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
      fun _ held => held.transfer forward same (fun _ _ b _ _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩),
      fun _ held => held.transfer forward same (fun _ _ b _ _ _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩),
      fun _ _ _ _ held => held.carry same balances⟩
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
      fun _ held => held.transfer forward same (fun _ _ b _ _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩),
      fun _ held => held.transfer forward same (fun _ _ b _ _ _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩),
      fun _ _ _ _ held => held.carry same balances⟩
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
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.toPq upgraded
    exact ⟨step, partials, fun _ => funded, fun _ => scheduled,
      fun early => absurd early (by change ¬ Fork.pq < Fork.pq; decide)⟩

private theorem preKeyCharge_upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t)
    (electra : .pectra ≤ s.fork) (valued : Bool) (candidate : Nat → Bool) :
    ∀ i, preKeyCharge candidate t.val.state i valued ≤
      preKeyCharge candidate s.state i valued := by
  have frame := upgradeFrame_upgradeNext ok
  obtain ⟨fork, state⟩ := s
  cases fork <;> simp +decide at electra
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, balances, _⟩ := upgradeToFulu_spec upgraded
    intro i
    refine Nat.le_of_eq ?_
    unfold preKeyCharge
    rw [epoch_of_slot (show _ = state.slot from frame.slot)]
    simp only [validators, balances, withdrawalMaxEffectiveBalance,
      show Fork.pectra ≤ .pectra from by decide,
      show Fork.pectra ≤ .fusaka from by decide]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, balances, _⟩ := upgradeToGloas_spec upgraded
    intro i
    refine Nat.le_of_eq ?_
    unfold preKeyCharge
    rw [epoch_of_slot (show _ = state.slot from frame.slot)]
    simp only [validators, balances, withdrawalMaxEffectiveBalance,
      show Fork.pectra ≤ .fusaka from by decide,
      show Fork.pectra ≤ .glamsterdam from by decide]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, balances, _⟩ := upgradeHezeFields_lists (config := config) state
    intro i
    refine Nat.le_of_eq ?_
    unfold preKeyCharge
    rw [epoch_of_slot (show _ = state.slot from frame.slot)]
    simp only [validators, balances, withdrawalMaxEffectiveBalance,
      show Fork.pectra ≤ .glamsterdam from by decide,
      show Fork.pectra ≤ .hegota from by decide]
  · obtain ⟨after, upgraded, rfl⟩ := ok
    intro i
    unfold preKeyCharge
    rw [epoch_of_slot (show _ = state.slot from frame.slot)]
    by_cases chosen : candidate i
    · simp only [chosen, ↓reduceIte]
      cases found : state.validators.data[i]? with
      | none =>
        have outside := Array.getElem?_eq_none_iff.mp found
        have gone : after.validators.data[i]? = none := Array.getElem?_eq_none
          (by rw [upgradeToPq_validators_size upgraded]; exact outside)
        simp [gone]
      | some v =>
        obtain ⟨w, found', holds⟩ := upgradeToPq_validator upgraded found
        have epochs := PqMigrated.epochs holds
        simp only [found', Option.map_some, Option.getD_some]
        by_cases stranded : StrandedWithdrawable (getCurrentEpoch state) w
        · -- A validator that can withdraw after the upgrade owes nothing.
          rw [ite_eq_left stranded]
          exact Nat.zero_le _
        · -- Otherwise it could not withdraw before, and its charge is the same.
          have before : ¬ StrandedWithdrawable (getCurrentEpoch state) v := fun early =>
            stranded ⟨by rw [holds.activationEpoch]; exact UInt64.lt_of_le_of_lt epochs.2.1 early.1,
              holds.kept.1.trans early.2.1,
              UInt64.le_iff_toNat_le.mpr ((PqMigrated.withdrawableEpoch_le holds).1.trans
                (UInt64.le_iff_toNat_le.mp early.2.2))⟩
          rw [ite_eq_right stranded, ite_eq_right before]
          rw [holds.activationEpoch, holds.kept.2.1, upgradeToPq_balances upgraded,
            withdrawalMaxEffectiveBalance_eq_of_electra (f := .hegota) (by decide) (by decide)
              holds.kept.2.2]
          -- The upgrade only lowers exits, so a valued charge only falls.
          cases valued <;> dsimp only
          · exact Nat.le_refl _
          · by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
            · simp only [pending, ↓reduceIte, Nat.le_refl]
            · simp only [pending, ↓reduceIte]
              by_cases late : getCurrentEpoch state < v.activationEpoch ∧
                  getCurrentEpoch state < w.exitEpoch
              · rw [ite_eq_left late, ite_eq_left ⟨late.1, UInt64.lt_of_lt_of_le late.2 epochs.2.1⟩]
              · rw [ite_eq_right late]
                exact Nat.zero_le _
    · simp [chosen]

private theorem CapStep.upgrades {s t : ForkedBeaconState preset}
    (caps : CapOrder preset)
    (ok : processUpgrades config checks s = .ok t) :
    CapStepR config s.state t.state ∧
      (∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      ((∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.state) ∧
      (.pectra ≤ s.fork → ∀ (valued : Bool) candidate i,
        preKeyCharge candidate t.state i valued ≤ preKeyCharge candidate s.state i valued) ∧
      ((.pectra ≤ t.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        ScheduledFree s.state → ScheduledFree t.state) ∧
      (t.fork < .pq → ∀ cutoff fund, (.pectra ≤ t.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        ScheduledFree s.state cutoff fund → ScheduledFree t.state cutoff fund) := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨last, assigned, retained, charge, reserve, general⟩ := ih next rest
    obtain ⟨first, partials, funded, scheduled, carried⟩ := CapStepR.upgrade caps nextOk
    exact ⟨first.trans last,
      (fun c => assigned c ∘ partials c),
      (fun capped => retained (first.capped capped) ∘ funded capped),
      fun electra valued candidate i =>
        Nat.le_trans (charge (Nat.le_trans electra first.forks) valued candidate i)
          (preKeyCharge_upgrade nextOk electra valued candidate i),
      fun capped => reserve
          (fun reached => first.capped (capped reached)) ∘
        scheduled (fun reached => capped (Nat.le_trans reached last.forks)),
      fun early cutoff fund capped => general early cutoff fund
          (fun reached => first.capped (capped reached)) ∘
        carried (Nat.lt_of_le_of_lt last.forks early) cutoff fund
          (fun reached => capped (Nat.le_trans reached last.forks))⟩
  | case2 s notDue =>
    cases ok
    exact ⟨CapStepR.refl _, fun _ => id, (fun _ => id), (fun _ _ _ _ => Nat.le_refl _),
      fun _ => id, fun _ _ _ _ => id⟩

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

/-- Each step of a run is a cap step and keeps the queued partials assigned. -/
private theorem CapStepR.run_all {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (caps : CapOrder preset) :
    CapStepR config s.state t.state ∧ (∀ c, PartialsAt c s.state → PartialsAt c t.state) := by
  induction run with
  | nil => exact ⟨CapStepR.refl _, fun _ => id⟩
  | snoc pre step ih =>
    obtain ⟨last, partials⟩ := CapStep.step step caps
    exact ⟨ih.1.trans last, fun c => partials c ∘ ih.2 c⟩

/-- A validator's withdrawal cap is at least the maximum effective balance before Electra. -/
theorem minimum_cap
    (caps : CapOrder preset)
    {h : Fork} (v : Validator) :
    preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v := by
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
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

private theorem CapStep.run_of {g s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (shared : Run config checks g s)
    (caps : CapOrder preset) (bound : Fork)
    (base : CapStepR config g.state s.state ∧
      (∀ c, PartialsAt c g.state → PartialsAt c s.state) ∧
      (Invariant g.state → Invariant s.state) ∧
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch s.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance s.state))
    (Q : ∀ {a}, Run config checks s a → Prop) (initial : Q .nil)
    (next : ∀ {a b}, (pre : Run config checks s a) → (step : Step config checks a b) →
      b.fork ≤ bound → CapStepR config g.state a.state →
      (∀ c, PartialsAt c g.state → PartialsAt c a.state) →
      (Invariant g.state → Invariant a.state) →
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch a.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance a.state) →
      Q pre → Q (pre.snoc step))
    (within : t.fork ≤ bound) :
    (CapStepR config g.state t.state ∧ (∀ c, PartialsAt c g.state → PartialsAt c t.state) ∧
      (Invariant g.state → Invariant t.state) ∧
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state)) ∧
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
          valid.exitsOrdered assigned finiteBefore capped valid.balancesMatch
          (fun early => (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
            (shared.append pre).chainSteps early).2)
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
  intro i v found _ future assigned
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
          valid.exitsOrdered (assigned True partials) capped valid.balancesMatch
          (fun before => by
            obtain ⟨_, _, _, _, initialized⟩ := genesis
            exact (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
              pre.chainSteps before).2)
          (fun altair => (pre.syncCommittee_activation_bounded genesis altair).1)
          (held finiteA)
      | slot ok =>
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        have slot := CapStepR.slot slotOk
        have upgrade := CapStep.upgrades caps upgrades
        exact upgrade.2.2.2.2.1 (fun _ => slot.1.capped capped)
          (slot.2.2.2.1 valid finiteA caps.activation aligned
            (minimum_cap caps)
            (first.targetsAt True targets)
            (funded genesis aligned finiteA) (held finiteA))) (Nat.le_refl _)
  exact ⟨whole.1.2.2.2 genesis aligned finite, whole.2 finite⟩

/-- Before Electra, a scheduled key without an exit keeps its activation reserve. -/
theorem run_scheduled_reserve {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    ScheduledEligibleBalance x.state := by
  intro _ i v found exit future assigned
  exact (run_scheduled_walk run genesis caps aligned finite).2
    i v found exit future assigned

/-- A key without an activation epoch or an exit keeps its effective balance funded.

From Electra, the eligible keys that are not yet active also keep their activation reserve. -/
theorem run_eligible_balance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state ∧ ScheduledEligibleBalanceElectra x.state := by
  obtain ⟨unassigned, scheduled⟩ :=
    run_scheduled_walk run genesis caps aligned finite
  refine ⟨unassigned, fun _ i v found exit guard future => ?_⟩
  by_cases far : v.activationEpoch = FAR_FUTURE_EPOCH
  · obtain ⟨⟨b, read, low⟩, minimum, unslashed⟩ := unassigned.reserve i v found (.inl exit) far
    exact ⟨fun _ => ⟨b, read, low⟩, minimum (guard.resolve_left (not_not.mpr far)), unslashed⟩
  · obtain ⟨minimum, funding, unslashed⟩ :=
      scheduled i v found exit (UInt64.lt_iff_toNat_lt.mp future) far
    exact ⟨funding, minimum, unslashed⟩

/-- A key without an activation epoch or an exit keeps its effective balance funded. -/
theorem run_unassigned_eligible_balance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state :=
  (run_eligible_balance run genesis caps aligned finite).1

/-- A slot step keeps the reserve of each key without an exit that activates two epochs on.

The two epochs count from the start of the step, so a crossing step keeps them one epoch on. -/
theorem run_slot_scheduled_reserve {g s t : ForkedBeaconState preset}
    (run : Run config checks g s) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (ok : advanceSlotAcross config checks s = .ok t) (early : t.fork < .pq)
    (finite : getCurrentEpoch s.state < FAR_FUTURE_EPOCH)
    {i : Nat} {w : Validator} (found : t.state.validators.data[i]? = some w)
    (exit : w.exitEpoch = FAR_FUTURE_EPOCH) (assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (distant : (getCurrentEpoch s.state).toNat + 1 < w.activationEpoch.toNat) :
    preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance ∧
      (∃ b, t.state.balances.data[i]? = some b ∧ w.effectiveBalance ≤ b) ∧
      w.slashed = false := by
  obtain ⟨first, -, invariant, funded⟩ := CapStepR.run run caps
  have valid := invariant genesis.invariant
  have capped := first.capped genesis.effectiveBalance_capped
  obtain ⟨-, targets⟩ := genesis_reached_queues True genesis
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have slot := CapStepR.slot slotOk
  have reserve := (CapStep.upgrades caps upgrades).2.2.2.2.2 early _ _
    (fun _ => slot.1.capped capped)
    (slot.2.2.2.2.1 valid finite caps.activation aligned (minimum_cap caps)
      (first.targetsAt True targets) (funded genesis aligned finite)
      (run_scheduled_walk run genesis caps aligned finite).2)
  obtain ⟨minimum, funding, unslashed⟩ := reserve i w found exit distant assigned
  exact ⟨minimum, funding distant, unslashed⟩

/-- A slot that assigns a future activation epoch to a key leaves it funded.

The key has no exit, a full reserve, a balance at least its effective balance, and no slashing. -/
theorem run_advance_fresh_reserve {g s : ForkedBeaconState preset} {t : BeaconState preset s.fork}
    (run : Run config checks g s) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (ok : advanceSlot config checks s.state = .ok t)
    (finite : getCurrentEpoch s.state < FAR_FUTURE_EPOCH)
    {i : Nat} {u v : Validator} (before : s.state.validators.data[i]? = some u)
    (unassigned : u.activationEpoch = FAR_FUTURE_EPOCH) (found : t.validators.data[i]? = some v)
    (exit : v.exitEpoch = FAR_FUTURE_EPOCH) (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (future : (getCurrentEpoch s.state).toNat < v.activationEpoch.toNat) :
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧
      (∃ b, t.balances.data[i]? = some b ∧ v.effectiveBalance ≤ b) ∧ v.slashed = false := by
  obtain ⟨first, -, invariant, funded⟩ := CapStepR.run run caps
  obtain ⟨-, targets⟩ := genesis_reached_queues True genesis
  exact (CapStepR.slot ok).2.2.2.2.2 (invariant genesis.invariant) finite caps.activation aligned
    (minimum_cap caps) (first.targetsAt True targets) (funded genesis aligned finite)
    (run_scheduled_walk run genesis caps aligned finite).2 i u v before unassigned found exit
    assigned future

/-- An assigned key kept as it was, at the same epoch, keeps its charge. -/
private theorem preKeyCharge_assigned {f : Fork} {s t : BeaconState preset f}
    (valued : Bool) (candidate : Nat → Bool) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v) (read : t.validators.data[i]? = some v)
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (exited : valued = true → ¬ getCurrentEpoch s < v.exitEpoch) :
    preKeyCharge candidate t i valued = preKeyCharge candidate s i valued := by
  unfold preKeyCharge
  rw [epoch, found, read]
  simp only [Option.map_some, Option.getD_some, assigned, ↓reduceIte]
  cases valued
  · rfl
  · simp only [exited rfl, and_false, ↓reduceIte]

/-- The pending deposits keep each validator at its index.

They only append new ones. -/
private theorem preKeyCharge_pending {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (valued : Bool) (candidate : Nat → Bool)
    (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) (held : UnassignedEligibleBalance s)
    (exits : ExitsOrdered s) (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (budget : Nat)
    (funded : (∑ i ∈ Finset.range t.validators.data.size,
      if (s.validators.data[i]?.map (fun v =>
        decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else ((t.balances.data[i]?.map UInt64.toNat).getD 0) -
        ((s.balances.data[i]?.map UInt64.toNat).getD 0)) +
      (t.depositBalanceToConsume electra).toNat ≤ budget) :
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i valued) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i valued) +
          budget := by
  have growth := (CapStep.pending (config := config) ok).2.2.2.1 matched valued candidate
  have epoch : getCurrentEpoch t = getCurrentEpoch s :=
    epoch_of_slot (frame_processPendingDeposits ok).slot
  have each (i : Nat) : preKeyCharge candidate t i valued ≤ preKeyCharge candidate s i valued +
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
        have second := UInt64.le_iff_toNat_le.mp (exits v member)
        have last := UInt64.lt_iff_toNat_lt.mp finite
        simp only [found, Option.map_some, Option.getD_some, decide_eq_true_eq] at withdrawn
        -- A withdrawable validator has exited, since its exit comes before its withdrawal.
        have exitedBefore : v.exitEpoch < FAR_FUTURE_EPOCH :=
          UInt64.lt_iff_toNat_lt.mpr (by change _ < 18446744073709551615 at last ⊢; omega)
        have kept := processPendingDeposits_entries ok i v found
        by_cases assigned : v.activationEpoch = FAR_FUTURE_EPOCH
        · -- Without an activation it exits first and is unslashed, so it can withdraw.
          have gone : StrandedWithdrawable (getCurrentEpoch s) v :=
            ⟨by rw [assigned]; exact exitedBefore, (held i v found assigned).1,
              UInt64.le_iff_toNat_le.mpr withdrawn⟩
          unfold preKeyCharge
          rw [epoch, kept]
          simp only [Option.map_some, Option.getD_some, ite_eq_left gone, ite_self,
            Nat.zero_le]
        · -- An assigned key that can withdraw has exited, so it owes no valued charge.
          rw [preKeyCharge_assigned valued candidate found kept epoch assigned (fun _ live => by
            have early := UInt64.lt_iff_toNat_lt.mp live
            omega)]
          omega
    · exact growth i
  have sums := Finset.sum_le_sum (s := Finset.range t.validators.data.size)
    (fun i _ => each i)
  rw [Finset.sum_add_distrib] at sums
  rw [preKeyCharge_sum_range valued candidate s
    (registryLifecycle_processPendingDeposits ok).size_le] at sums
  omega

private theorem preKeyCharge_epoch {f : Fork} {s t : BeaconState preset f}
    (electra : .pectra ≤ f)
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    (aligned : MaxEffectiveBalancesAligned preset)
    (minimum : ∀ {h : Fork} (v : Validator),
      preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v)
    (valid : Invariant s) (ordered : ActivationExitOrPassed s) {valued : Bool}
    (targets : TargetsAt (valued = true) s)
    (held : UnassignedEligibleBalance s) (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (candidate : Nat → Bool) (cap : Nat)
    (pendingLaw : ∀ (a b : BeaconState preset f),
      processPendingDeposits config checks a electra = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume electra).toNat ≤
          (a.depositBalanceToConsume electra).toNat + cap)
    (ok : processEpoch config checks s = .ok t) :
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i valued) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i valued) +
          (s.depositBalanceToConsume electra).toNat + cap := by
  let pendingStage : EpochStage → Bool := fun k =>
    match k with | .pendingDeposits => true | _ => false
  let total (a : BeaconState preset f) :=
    (∑ i ∈ Finset.range a.validators.data.size, preKeyCharge candidate a i valued) +
      (a.depositBalanceToConsume electra).toNat
  let Q (rest : List EpochStage) (a : BeaconState preset f) :=
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ a = s) ∧
      a.slot = s.slot ∧
      ActivationExitOrPassed a ∧ ExitsOrdered a ∧ a.RegistryIndexable ∧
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
    have scheduleStep := epoch_schedule_step edge first
    refine ⟨scheduleStep.1, edge.slot_eq.trans slot,
      edge.activationExitOrPassed activationOrder, ?_, edge.registryIndexable indexable,
      scheduleStep.2 valid checkpoint, ?_⟩
    · by_cases justification : k = .justification
      · subst k
        obtain ⟨validators, _, _⟩ := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
        simpa only [ExitsOrdered, validators] using exits
      · exact (EpochStage.Edge.frame edge justification).exitsOrdered exits
    · by_cases pending : k = .pendingDeposits
      · subst k
        have processed : processPendingDeposits config checks a electra = .ok b := by
          simpa only [EpochStage.Edge, electra, ↓reduceDIte] using edge
        have paid := preKeyCharge_pending valued candidate processed
          (matched valid.balancesMatch)
          (funded valid.registryIndexable activation aligned.1 minimum valid.balancesMatch
            targets.old held) exits finiteA _
          (pendingLaw a b processed (matched valid.balancesMatch))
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
            targets.old held)
          activationOrder
          (previous.targetsAt _ targets) (UInt64.lt_of_le_of_lt checkpoint finite)
          candidate
        have summed := Finset.sum_le_sum (s := Finset.range b.validators.data.size)
          (fun i _ => keywise i)
        rw [preKeyCharge_sum_range valued candidate a edge.registryLifecycle.size_le] at summed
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

private theorem preKeyCharge_slot {f : Fork} {s t : BeaconState preset f}
    (electra : .pectra ≤ f) (valued : Bool) (candidate : Nat → Bool) (cap : Nat)
    (epochBound : ∀ (a b : BeaconState preset f),
      processSlot s = .ok a →
      getCurrentEpoch s < FAR_FUTURE_EPOCH →
      a.validators = s.validators → a.balances = s.balances →
      a.slot = s.slot → a.depositBalanceToConsume = s.depositBalanceToConsume →
      processEpoch config checks a = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i valued) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i valued) +
            (s.depositBalanceToConsume electra).toNat + cap)
    (ok : advanceSlot config checks s = .ok t) :
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i valued) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i valued) +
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
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := epochIfLast_cases run.epochedOk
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
    have epochedSlot : run.epoched.slot = run.cached.slot := by
      obtain ⟨_, justifiedOk, frame⟩ := processEpoch_frame epochedOk
      exact frame.slot.trans (processJustificationAndFinalization_slot justifiedOk)
    -- The epoch only grows at the new slot, so no charge rises.
    have later : getCurrentEpoch run.epoched ≤ getCurrentEpoch run.result := by
      apply UInt64.le_iff_toNat_le.mpr
      simp only [getCurrentEpoch_toNat, epochedSlot, slot]
      exact Nat.div_le_div_right (by omega)
    have lowered := preKeyCharge_balance valued candidate (s := run.epoched) (t := run.result) rfl
      later (fun _ => 0) (fun _ => by simp)
    have summed : (∑ i ∈ Finset.range run.result.validators.data.size,
        preKeyCharge candidate run.result i valued) ≤
        ∑ i ∈ Finset.range run.epoched.validators.data.size,
          preKeyCharge candidate run.epoched i valued :=
      Finset.sum_le_sum fun i _ => by simpa using lowered i
    have steps : (getCurrentEpoch run.result).toNat - (getCurrentEpoch s).toNat = 1 := by
      simp only [getCurrentEpoch_toNat]
      exact difference
    rw [steps, Nat.mul_one]
    exact (Nat.add_le_add_right summed _).trans paid
  · rw [AdvanceSlotRun.result, same]
    have epoch := nextSlot_epoch_of_inside sum inside
    have difference : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat -
        s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = 0 := by omega
    have epochSame : getCurrentEpoch { run.cached with slot := run.next } = getCurrentEpoch s := by
      apply UInt64.toNat_inj.mp
      simp only [getCurrentEpoch_toNat]
      exact epoch
    have charges := preKeyCharge_congr valued candidate (t := { run.cached with slot := run.next })
      (congrArg (·.data) fields.1) (congrArg (·.data) fields.2.1) epochSame
    have sizes :
        ({ run.cached with slot := run.next } : BeaconState preset f).validators.data.size =
          s.validators.data.size := congrArg (·.data.size) fields.1
    rw [Finset.sum_congr (congrArg Finset.range sizes) (fun i _ => charges i)]
    simp only [getCurrentEpoch_toNat, difference, Nat.mul_zero, Nat.add_zero, fields.2.2,
      Nat.le_refl]

private theorem preKeyCharge_upgrades {s t : ForkedBeaconState preset}
    (electra : .pectra ≤ s.fork)
    (valued : Bool) (candidate : Nat → Bool)
    (charge : ∀ i, preKeyCharge candidate t.state i valued ≤
      preKeyCharge candidate s.state i valued)
    (ok : processUpgrades config checks s = .ok t) :
    (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i valued) +
      (t.state.depositBalanceToConsume (Nat.le_trans electra
        (processUpgrades_fork_le ok))).toNat ≤
        (∑ i ∈ Finset.range s.state.validators.data.size,
          preKeyCharge candidate s.state i valued) +
          (s.state.depositBalanceToConsume electra).toNat := by
  have total :
      (∑ i ∈ Finset.range t.state.validators.data.size,
        preKeyCharge candidate t.state i valued) ≤
        ∑ i ∈ Finset.range s.state.validators.data.size,
          preKeyCharge candidate s.state i valued := by
    rw [← preKeyCharge_sum_range valued candidate t.state
      (Nat.le_max_right s.state.validators.data.size t.state.validators.data.size),
      ← preKeyCharge_sum_range valued candidate s.state (Nat.le_max_left _ _)]
    exact Finset.sum_le_sum (fun i _ => charge i)
  have carry := depositCarry_processUpgrades ok
  have later : .pectra ≤ t.fork := Nat.le_trans electra (processUpgrades_fork_le ok)
  simp only [electra, later, ↓reduceDIte] at carry
  rw [carry]
  exact Nat.add_le_add_right total _

private theorem preKeyCharge_step {s t : ForkedBeaconState preset}
    (caps : CapOrder preset)
    (electra : .pectra ≤ s.fork)
    (valued : Bool) (candidate : Nat → Bool) (cap : Nat)
    (blocks : ∀ (engine : ExecutionEngine preset s.fork)
      (block : BeaconBlock preset s.fork) (b : BeaconState preset s.fork),
      processBlock config checks engine s.state block = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i valued) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.state.validators.data.size,
            preKeyCharge candidate s.state i valued) +
            (s.state.depositBalanceToConsume electra).toNat)
    (epochs : ∀ (a b : BeaconState preset s.fork),
      processSlot s.state = .ok a →
      getCurrentEpoch s.state < FAR_FUTURE_EPOCH →
      a.validators = s.state.validators → a.balances = s.state.balances →
      a.slot = s.state.slot → a.depositBalanceToConsume = s.state.depositBalanceToConsume →
      processEpoch config checks a = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i valued) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.state.validators.data.size,
            preKeyCharge candidate s.state i valued) +
            (s.state.depositBalanceToConsume electra).toNat + cap)
    (step : Step config checks s t) :
    (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i valued) +
      (if h : .pectra ≤ t.fork then (t.state.depositBalanceToConsume h).toNat else 0) ≤
        (∑ i ∈ Finset.range s.state.validators.data.size,
          preKeyCharge candidate s.state i valued) +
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
    have bound := preKeyCharge_slot electra valued candidate cap epochs slotOk
    have up := CapStep.upgrades caps upgrades
    have unchanged := preKeyCharge_upgrades (s := ⟨s.fork, advanced⟩) electra valued candidate
      (up.2.2.2.1 electra valued candidate) upgrades
    have slot := processUpgrades_slot upgrades
    have later : Fork.pectra ≤ t.fork :=
      Nat.le_trans electra (processUpgrades_fork_le (forked := ⟨s.fork, advanced⟩) upgrades)
    simp only [later, ↓reduceDIte]
    refine Nat.le_trans unchanged ?_
    simpa only [getCurrentEpoch, slot] using bound

/-- Along a run from `x`, the charges and the deposit carry grow by at most `cap` per epoch.

Each pass of the pending deposits adds at most `cap`, and no block moves the carry.

From Electra, it holds at every later fork, PQ included.

The valued charge needs the proposer and the sync committee activated at each state of the run. -/
theorem preKeyCharge_run {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (head : Run config checks x u)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (electra : .pectra ≤ x.fork) (valued : Bool)
    (activated : valued = true → ∀ {a : ForkedBeaconState preset}, Run config checks x a →
      a.fork ≤ u.fork → ProposerActivated a.state ∧
        ∀ altair : .altair ≤ a.fork ∧ a.fork < .pq,
          ∀ key ∈ (a.state.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), a.state.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              v.activationEpoch ≤ getCurrentEpoch a.state)
    (candidate : Nat → Bool) (cap : Nat)
    (pendingLaw : ∀ {f : Fork} (a b : BeaconState preset f) (e : .pectra ≤ f),
      f ≤ u.fork → processPendingDeposits config checks a e = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume e).toNat ≤ (a.depositBalanceToConsume e).toNat + cap)
    (blockLaw : ∀ {f : Fork} (a b : BeaconState preset f)
      (engine : ExecutionEngine preset f) (block : BeaconBlock preset f),
      f ≤ u.fork → processBlock config checks engine a block = .ok b →
      b.depositBalanceToConsume = a.depositBalanceToConsume) :
    (∑ i ∈ Finset.range u.state.validators.data.size, preKeyCharge candidate u.state i valued) +
      (if h : .pectra ≤ u.fork then (u.state.depositBalanceToConsume h).toNat else 0) ≤
        (∑ i ∈ Finset.range x.state.validators.data.size,
          preKeyCharge candidate x.state i valued) +
          (x.state.depositBalanceToConsume electra).toNat +
            cap * ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) := by
  let total (a : ForkedBeaconState preset) :=
    (∑ i ∈ Finset.range a.state.validators.data.size, preKeyCharge candidate a.state i valued) +
      (if h : .pectra ≤ a.fork then (a.state.depositBalanceToConsume h).toNat else 0)
  let Q := fun {a : ForkedBeaconState preset} (_ : Run config checks x a) =>
    .pectra ≤ a.fork ∧ getCurrentEpoch x.state ≤ getCurrentEpoch a.state ∧
      total a ≤ total x + cap *
        ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat)
  have result := CapStep.run_of head shared caps u.fork (CapStepR.run shared caps)
    Q
    ⟨electra, UInt64.le_refl _, by simp [total]⟩
    (fun {a b} pre step within first partials invariant funded previous => by
      have last := (CapStep.step step caps).1
      refine ⟨Nat.le_trans previous.1 last.forks,
        UInt64.le_trans previous.2.1 last.forward, ?_⟩
      obtain ⟨_, _, initialProposers⟩ := genesis_assigned_queues genesis
      have valid := invariant genesis.invariant
      obtain ⟨_, _, _, phase0, initialized⟩ := genesis
      have withinA := Nat.le_trans last.forks within
      have reachable := shared.append pre
      have ordered := reachable.activationExitOrPassed ⟨_, _, _, phase0, initialized⟩
      have capped := first.capped
        (Genesis.effectiveBalance_capped ⟨_, _, _, phase0, initialized⟩)
      -- The queued consolidations name activated validators, as the valued charge needs.
      have targets := first.targetsAt (valued = true)
        (genesis_reached_queues (valued = true) ⟨_, _, _, phase0, initialized⟩).2
      have paid := preKeyCharge_step caps previous.1
        valued candidate cap
        (fun engine block after ok => by
          have charge := (CapStepR.block caps.compounding ok).2.2.2.1 valued previous.1
            (first.proposers initialProposers) valid.balancesMatch
            (fun earlyA => (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
              reachable.chainSteps earlyA).2)
            (fun altair => (reachable.syncCommittee_activation_assigned
              ⟨_, _, _, phase0, initialized⟩ altair).1)
            (fun valuedTrue => activated valuedTrue pre withinA) candidate
          have summed := Finset.sum_le_sum (s := Finset.range after.validators.data.size)
            (fun i _ => charge i)
          rw [preKeyCharge_sum_range valued candidate a.state
            (frame_processBlock ok).registryGrows] at summed
          rw [blockLaw _ _ engine block withinA ok]
          omega)
        (fun cached after cacheOk finiteA validators balances slot carry ok => by
          have held := funded ⟨_, _, _, phase0, initialized⟩ aligned finiteA
          have cacheValid := (frame_processSlot cacheOk).invariant valid
          have cacheTargets : TargetsAt (valued = true) cached := by
            obtain ⟨_, rfl⟩ := processSlot_ok cacheOk
            exact targets
          have epoch := preKeyCharge_epoch previous.1 caps.activation aligned
            (minimum_cap caps) cacheValid
            (by simpa only [ActivationExitOrPassed, getCurrentEpoch, validators, slot]
              using ordered) cacheTargets
            (held.transfer (forward_of_slot slot) (congrArg (·.data) validators)
              (fun i v amount found _ pending read low =>
                ⟨amount, by rw [balances]; exact read, low⟩))
            (by simpa only [getCurrentEpoch, slot] using finiteA) candidate cap
            (fun c d ok matched => pendingLaw c d previous.1 withinA ok matched) ok
          have charges := preKeyCharge_congr valued candidate (congrArg (·.data) validators)
            (congrArg (·.data) balances) (epoch_of_slot slot)
          rw [Finset.sum_congr (congrArg Finset.range (congrArg (·.data.size) validators))
            (fun i _ => charges i), carry] at epoch
          exact epoch) step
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
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge false,
    fun held early => scheduled (held early)⟩

theorem CapStep.processDeposit {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) :
    CapStep config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (BalancesMatch s → ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.processDeposit ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old,
    fun electra matched => charge electra matched false,
    fun matched held early => scheduled matched (held early)⟩

theorem CapStep.registry {f : Fork} {s t : BeaconState preset f}
    (ok : processRegistryUpdates config s = .ok t) :
    CapStep config s t ∧
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (.pectra ≤ f → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → ActivationExitOrPassed s →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        UnassignedEligibleBalance s → ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.registry ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old,
    fun electra activation funded passed finite => charge electra activation funded passed finite
      false,
    fun activation finite funded held early => scheduled activation finite funded (held early)⟩

theorem CapStep.blsChange {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.blsChange ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge false,
    fun held early => scheduled (held early)⟩

theorem CapStep.consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) := by
  obtain ⟨step, funded, partials, charge, _⟩ := CapStepR.consolidationRequest order ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge false⟩

theorem CapStep.withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) := by
  obtain ⟨step, funded, partials, charge, _⟩ := CapStepR.withdrawalRequest ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge false⟩

theorem CapStep.proposerSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.proposerSlashing ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old,
    fun proposers => charge false proposers (fun no => absurd no Bool.false_ne_true),
    fun held early => scheduled (held early)⟩

theorem CapStep.attesterSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.attesterSlashing ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old,
    fun proposers => charge false proposers (fun no => absurd no Bool.false_ne_true),
    fun held early => scheduled (held early)⟩

theorem CapStep.block {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processBlock config checks engine s block = .ok t) :
    CapStep config s t ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (ExitsOrdered s → AssignedPartials s →
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        BalancesMatch s → (f < .pq → PubkeysDistinct s) →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (.pectra ≤ f → AssignedProposers s →
        BalancesMatch s → (f < .pq → PubkeysDistinct s) →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        ∀ candidate i,
          preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ExitsOrdered s →
        EffectiveBalancesCapped s → BalancesMatch s → (f < .pq → PubkeysDistinct s) →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1) →
        ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, partials, funded, charge, scheduled⟩ := CapStepR.block order ok
  exact ⟨step.toCapStep, fun held => (partials False held.at).old, funded,
    fun electra proposers matched unique assigned => charge false electra proposers matched
      unique assigned (fun no => absurd no Bool.false_ne_true),
    fun exits capped matched unique bounded held earlyPectra =>
      scheduled exits
        (fun electra => (Nat.not_le_of_lt earlyPectra electra).elim) capped matched unique
        bounded (held earlyPectra)⟩

theorem CapStep.epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) :
    CapStep config s t ∧ (AssignedPartials s → AssignedPartials t) ∧
      (s.RegistryIndexable →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        AssignedTargets s → UnassignedEligibleBalance s → ScheduledEligibleBalance s →
          ScheduledEligibleBalance t ((getCurrentEpoch s).toNat + 1)) := by
  obtain ⟨step, partials, funded, scheduled, -⟩ := CapStepR.epoch ok
  exact ⟨step.toCapStep, fun held => (partials False held.at).old, funded,
    fun valid finite activation aligned caps _ unassigned held early =>
      scheduled valid finite activation aligned caps
        (fun electra => (Nat.not_le_of_lt early electra).elim) unassigned (held early)⟩

theorem CapStep.slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) :
    CapStep config s t ∧ (AssignedPartials s → AssignedPartials t) ∧
      (s.RegistryIndexable →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ {h : Fork} (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v) →
        AssignedTargets s → UnassignedEligibleBalance s → ScheduledEligibleBalance s →
          ScheduledEligibleBalance t) := by
  obtain ⟨step, partials, funded, scheduled, -, -⟩ := CapStepR.slot ok
  exact ⟨step.toCapStep, fun held => (partials False held.at).old, funded,
    fun valid finite activation aligned caps _ unassigned held early =>
      scheduled valid finite activation aligned caps
        (fun electra => (Nat.not_le_of_lt early electra).elim) unassigned (held early)⟩

/-- An upgrade is a cap step, and it keeps the queued and the scheduled balances.

The upgrade to PQ is one: it only lowers exits. -/
theorem CapStep.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (ok : upgradeNext config checks s = .ok t) :
    CapStep config s.state t.val.state ∧
      (AssignedPartials s.state → AssignedPartials t.val.state) ∧
      ((∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.val.state) ∧
      (ScheduledEligibleBalance s.state → ScheduledEligibleBalance t.val.state) := by
  obtain ⟨step, partials, funded, scheduled, -⟩ := CapStepR.upgrade caps ok
  exact ⟨step.toCapStep, fun held => (partials False held.at).old, funded,
    fun held early =>
      scheduled (fun reached => (Nat.not_le_of_lt early reached).elim)
        (held (Nat.lt_trans t.property early))⟩

/-- Along a run, each step is a cap step, and the invariant of the transition is kept.

The queued partial withdrawals stay assigned.

An unassigned validator keeps its eligible balance.

That needs a run from genesis, aligned caps and a finite epoch. -/
theorem CapStep.run {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (caps : CapOrder preset) :
    CapStep config s.state t.state ∧
      (AssignedPartials s.state → AssignedPartials t.state) ∧
      (Invariant s.state → Invariant t.state) ∧
      (Genesis (config := config) (checks := checks) s →
        MaxEffectiveBalancesAligned preset →
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  ⟨(CapStepR.run_all run caps).1.toCapStep,
    fun held => ((CapStepR.run_all run caps).2 False held.at).old,
    fun held => Run.invariant held run,
    fun genesis => (CapStepR.run run caps).2.2.2 genesis⟩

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

/-- The upgrades due at a slot are a cap step.

The upgrade to PQ is one: it only lowers exits. -/
theorem CapStep.processUpgrades {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (ok : processUpgrades config checks s = .ok t) :
    CapStep config s.state t.state :=
  (CapStep.upgrades caps ok).1.toCapStep

end Internal

end EthLib.Consensus
