module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Trace
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.SlashingsHistory
import EthLib.Consensus.Proofs.Transition.ValidatorStep
import Batteries.Data.UInt
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Mass slashing correlation-penalty escape

On Electra and Fulu, the exit churn bounds the slashed stake that can pay the correlation penalty.

If 12 million ETH with no exit yet is slashed in 225 epochs, at most 3,136,768 ETH can pay.

That holds while no slashing follows the window.

The exit churn and the slashing rules follow the Electra beacon chain specification and [EIP-7251].

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#specification
-/

set_option autoImplicit false

namespace EthLib.Consensus.DirectSafety

open EthLib EthLib.Base EthLib.Consensus EpochStage EpochTrace

/-- The first fork is at least Electra and the second is before Gloas. -/
private abbrev ElectraFulu (f g : Fork) : Prop := .pectra ≤ f ∧ g < .glamsterdam

section Helpers

variable {f g : Fork} {s t u : BeaconState .mainnet f} {horizon E i : ℕ} {j : ValidatorIndex}
  {v w : Validator} {checks : SignatureChecks} {o x y m n z : ForkedBeaconState .mainnet}
  {r : Run Config.mainnet checks x y}

/-- Whether validator `i` is marked slashed in state `s`. -/
private def slashedAt (s : BeaconState .mainnet f) (i : ℕ) : Bool :=
  (slashedFlagAt s i).getD false

/-- The exit epoch of validator `i` in state `s`, defaulting to `FAR_FUTURE_EPOCH`. -/
private def exitEpochAt (s : BeaconState .mainnet f) (i : ℕ) : Epoch :=
  (s.validators.data[i]?.map (·.exitEpoch)).getD FAR_FUTURE_EPOCH

/-- The effective balance of validator `i` in state `s`, defaulting to zero. -/
private def effectiveBalanceAt (s : BeaconState .mainnet f) (i : ℕ) : ℕ :=
  (s.validators.data[i]?.map (·.effectiveBalance.toNat)).getD 0

/-- The current epoch of state `s` as a natural number. -/
private def currentEpochNat (s : BeaconState .mainnet f) : ℕ := (getCurrentEpoch s).toNat

/-- Slashings vector, slot, and exit-queue fields are unchanged. -/
private def QueueUnchanged (s t : BeaconState .mainnet f) : Prop :=
  t.slashings = s.slashings ∧ t.slot = s.slot ∧
    t.earliestExitEpoch = s.earliestExitEpoch ∧
    t.exitBalanceToConsume = s.exitBalanceToConsume

/-- Queue fields and validator registry entries are unchanged. -/
private def RegistryUnchanged (s t : BeaconState .mainnet f) : Prop :=
  QueueUnchanged s t ∧ t.validators.data = s.validators.data

private theorem RegistryUnchanged.refl (s : BeaconState .mainnet f) : RegistryUnchanged s s :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem RegistryUnchanged.trans (a : RegistryUnchanged s t) (b : RegistryUnchanged t u) :
    RegistryUnchanged s u := by
  unfold RegistryUnchanged QueueUnchanged at *
  grind

/-- Exit churn left through epoch `horizon`: the carry, then 256 ETH per epoch.

The count starts after the current epoch plus 4, since the first exit epoch is 5 epochs ahead.

The Electra beacon chain specification sets this cap, `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
-/
private def churnBudget (horizon : ℕ) (s : BeaconState .mainnet f) : ℕ :=
  if e : .pectra ≤ f then
    let start := max (s.earliestExitEpoch e).toNat (currentEpochNat s + 4)
    if start ≤ horizon then (s.exitBalanceToConsume e).toNat + (horizon - start) * 256000000000
    else 0
  else 0

/-- Slashings vector is preserved and exit churn budget does not grow. -/
private structure ChurnMono (s : BeaconState .mainnet f) (t : BeaconState .mainnet g) : Prop where
  slashingsEq : t.slashings = s.slashings
  budgetLe : ∀ horizon, churnBudget horizon t ≤ churnBudget horizon s

private theorem ChurnMono.trans {u : BeaconState .mainnet g} (a : ChurnMono s t)
    (b : ChurnMono t u) :
    ChurnMono s u :=
  ⟨b.1.trans a.1, fun horizon => Nat.le_trans (b.2 horizon) (a.2 horizon)⟩

private theorem churnMono_of_unchanged (h : QueueUnchanged s t := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    ChurnMono s t :=
  ⟨h.1, fun horizon => (show churnBudget horizon t = churnBudget horizon s by
    by_cases e : .pectra ≤ f <;> simp [churnBudget, currentEpochNat, getCurrentEpoch, h.2, e]).le⟩

/-- One validator entry is updated while slashings stay fixed and churn budget does not grow. -/
private abbrev ValidatorUpdated (s t : BeaconState .mainnet f) (i : ℕ) (w : Validator) : Prop :=
  ChurnMono s t ∧ t.validators.data = s.validators.data.setIfInBounds i w

/-- Scheduling an exit that lands by epoch `horizon` spends that balance from the churn budget. -/
private theorem churn_update_le (e : ElectraFulu f f) {a : Gwei} {exitEp : Epoch}
    (ok : computeExitEpochAndUpdateChurn Config.mainnet s e.1 a = .ok (t, exitEp)) :
    ChurnMono s t ∧ t.validators.data = s.validators.data ∧
      ∀ horizon, (if exitEp.toNat ≤ horizon then a.toNat else 0) + churnBudget horizon t ≤
        churnBudget horizon s := by
  have ⟨r, hr⟩ := computeExitEpochAndUpdateChurn_steps ok
  cases hr
  suffices h : _ from ⟨⟨rfl, fun horizon => Nat.le_trans (Nat.le_add_left ..) (h horizon)⟩, rfl, h⟩
  intro horizon
  have cap : r.perEpochChurn.toNat ≤ 256000000000 := by
    have h := r.perEpochChurnOk
    have g : ¬ Fork.glamsterdam ≤ f := Nat.not_le.mpr e.2
    simp only [exitChurnLimitAtFork, g, ↓reduceIte, getActivationExitChurnLimit,
      bind_ok_iff, pure_eq_ok, Except.ok.injEq] at h
    have ⟨w, _, h⟩ := h
    rw [← h, UInt64.toNat_min]
    exact min_le_left ..
  have ⟨_, hFirst⟩ := computeActivationExitEpoch_ok_iff.mp r.firstEpochOk
  change _ = currentEpochNat s + 5 at hFirst
  have placedBound E l := placeInChurnQueue_window_le _ [⟨r.firstEpoch, r.perEpochChurn, a⟩]
    E l r.epoch r.left (by simpa using cap)
  simp only [List.foldlM, bind_pure, List.map, List.sum_cons, List.sum_nil,
    Nat.add_zero] at placedBound
  simp only [churnBudget, e.1, ↓reduceDIte]
  change _ + (if max r.epoch.toNat (currentEpochNat s + 4) ≤ horizon then _ else 0) ≤ _
  by_cases h : s.earliestExitEpoch e.1 < r.firstEpoch
  · have hAdd : (getCurrentEpoch s + 4).toNat = currentEpochNat s + 4 := by
      have := r.firstEpoch.toNat_lt
      simp [currentEpochNat] at *
      omega
    have hMax {E} (hE : E.toNat < currentEpochNat s + 5) : max E r.firstEpoch = r.firstEpoch := by
      rw [← UInt64.toNat_inj, UInt64.toNat_max]
      omega
    have hlt : getCurrentEpoch s + 4 < r.firstEpoch := by
      rw [UInt64.lt_iff_toNat_lt]
      omega
    have p := placedBound (getCurrentEpoch s + 4) 0 (Eq.trans (by
      simp only [placeInChurnQueue, hMax (UInt64.lt_iff_toNat_lt.mp h |>.trans_eq hFirst),
        hMax (E := getCurrentEpoch s + 4) (by omega), h, hlt, ↓reduceIte]) r.placed)
    rw [hAdd] at p
    simp [UInt64.lt_iff_toNat_lt] at h p
    split <;> split <;> split <;> omega
  · have p := placedBound _ _ r.placed
    simp only [UInt64.lt_iff_toNat_lt] at h
    split <;> split <;> split <;> omega

private theorem validatorUpdated_setValidatorAt (ok : s.setValidatorAt i w = .ok t) :
    ValidatorUpdated s t i w := by
  obtain ⟨b, rfl⟩ := setValidatorAt_ok ok
  exact ⟨churnMono_of_unchanged, by simp [Array.setIfInBounds, BeaconState.putValidator, b]⟩

private theorem validatorUpdated_setValidator (ok : s.setValidator j w = .ok t) :
    ValidatorUpdated s t j.toNat w :=
  validatorUpdated_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

/-- Initiating an exit updates at most one validator and spends churn when it had no exit yet. -/
private theorem initiateValidatorExit_spend (e : ElectraFulu f f)
    -- Initiating an exit succeeds.
    (ok : initiateValidatorExit Config.mainnet s j = .ok t) :
    -- The validator is updated in place without changing its slash flag or effective balance.
    ∃ v w, ValidatorUpdated s t j.toNat w ∧ s.validators.data[j.toNat]? = some v ∧
      w.slashed = v.slashed ∧ w.effectiveBalance = v.effectiveBalance ∧
      -- Its exit epoch is assigned and stays unchanged if it was already assigned.
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w = v) ∧
      -- With no exit yet, an exit landing by `horizon` spends its balance from the churn budget.
      (v.exitEpoch = FAR_FUTURE_EPOCH →
        ∀ horizon, (if w.exitEpoch.toNat ≤ horizon then v.effectiveBalance.toNat else 0) +
          churnBudget horizon t ≤ churnBudget horizon s) := by
  obtain ⟨v, a, ⟨h, rfl⟩ | ⟨far, q, exitEp, d, hq, hw, hs⟩⟩ := initiateValidatorExit_ok ok
  all_goals have a := getValidator_eq_ok_iff.mp a
  · exact ⟨v, v, ⟨churnMono_of_unchanged, by
      simp [Array.setIfInBounds, Array.getElem?_eq_some_iff] at *
      grind⟩, a, rfl, rfl, h, fun _ => rfl, fun k => absurd k h⟩
  simp only [exitEpochAndUpdateChurnAtFork, e.1, ↓reduceDIte] at hq
  have c := churn_update_le e hq
  have p := validatorUpdated_setValidator hs
  have k : _ = s.validators.data := c.2.1
  refine ⟨v, { v with exitEpoch := exitEp, withdrawableEpoch := d },
    ⟨.trans (t := q) ⟨c.1.1, c.1.2⟩ p.1, k ▸ p.2⟩, a, rfl, rfl, ?_,
    fun k => absurd far k,
    fun _ horizon => Nat.le_trans (Nat.add_le_add_left (p.1.2 horizon) _) (c.2.2 horizon)⟩
  rintro ⟨⟩
  exact absurd (Uint64.addChecked_ok_iff.mp hw).1 (by decide)

/-- Non-slashing state step: churn budget never grows, slash flags and assigned exits stay fixed. -/
private structure NonSlashingStep (s t : BeaconState .mainnet f) : Prop extends ChurnMono s t where
  fixed : ∀ i, slashedAt t i = slashedAt s i ∧
    (exitEpochAt s i ≠ FAR_FUTURE_EPOCH → exitEpochAt t i = exitEpochAt s i)

private theorem NonSlashingStep.of_unchanged
    (h : RegistryUnchanged s t := by exact .refl _) : NonSlashingStep s t :=
  ⟨churnMono_of_unchanged h.1, fun i => by simp [slashedAt, slashedFlagAt, exitEpochAt, h.2]⟩

private theorem NonSlashingStep.refl (s : BeaconState .mainnet f) : NonSlashingStep s s :=
  .of_unchanged

private theorem NonSlashingStep.trans (a : NonSlashingStep s t) (b : NonSlashingStep t u) :
    NonSlashingStep s u :=
  ⟨a.1.trans b.1, by grind [a.2, b.2]⟩

private theorem NonSlashingStep.of_set (h : s.validators.data[i]? = some v)
    (k : ValidatorUpdated s t i w) (a : w.slashed = v.slashed)
    (b : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch = v.exitEpoch) : NonSlashingStep s t :=
  ⟨k.1, fun idx => by
    simp only [slashedAt, slashedFlagAt, exitEpochAt, k.2, Array.getElem?_setIfInBounds]
    have := (Array.getElem?_eq_some_iff.mp h).1
    split <;> simp_all⟩

private theorem NonSlashingStep.of_exit (e : ElectraFulu f f)
    (ok : initiateValidatorExit Config.mainnet s j = .ok t) : NonSlashingStep s t :=
  have ⟨_, _, k, h, r, _, _, y, _⟩ := initiateValidatorExit_spend e ok
  .of_set h k r fun z => by rw [y z]

private theorem NonSlashingStep.of_add {k : Cryptography.Bls.BLSPubkey} {c : Bytes32}
    {a : Gwei} (ok : addValidatorToRegistry s k c a = .ok t) : NonSlashingStep s t := by
  have p := addValidatorToRegistry_validators_eq_push ok
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
  refine ⟨churnMono_of_unchanged, fun i => ?_⟩
  unfold slashedAt slashedFlagAt exitEpochAt
  rw [p, Array.getElem?_push]
  by_cases hi : i < s.validators.data.size
  · simp [hi, Nat.ne_of_lt hi]
  · by_cases heq : i = s.validators.data.size
    · simp [heq, validatorOfDeposit, validatorOfRounded]
    · simp [hi, heq]

private theorem registryUnchanged_of_setBalance (h : ∃ b, s.setBalance j b = .ok t) :
    RegistryUnchanged s t := by
  have ⟨_, h⟩ := h
  obtain ⟨_, rfl⟩ := setBalance_ok h
  exact .refl _

private theorem NonSlashingStep.of_requests {b : BeaconBlockBody .mainnet f} {e : ElectraFulu f f}
    (ok : processExecutionRequests Config.mainnet s b e = .ok t) : NonSlashingStep s t := by
  refine processExecutionRequests_step_of NonSlashingStep .refl .trans
    (fun h => ?_) (fun ok => ?_) (fun ok => ?_) ok
  · obtain ⟨_, rfl⟩ := processDepositRequest_ok h
    exact .of_unchanged
  · rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, h⟩ | ⟨_, _, _, _, ok⟩
    · exact .of_unchanged
    · exact .of_exit e h
    · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
      have ⟨_, _, _, _, ok⟩ := ok
      split at ok
      · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
        obtain ⟨⟨q, _⟩, h, _, _, _, _, rfl⟩ := ok
        have c := churn_update_le e h
        exact .trans (t := q)
          ⟨c.1, fun i => by simp [slashedAt, slashedFlagAt, exitEpochAt, c.2.1]⟩ .of_unchanged
      · cases ok
        exact .of_unchanged
  · rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, h⟩ | ⟨_, _, _, _, a, h⟩
    · exact .of_unchanged
    · obtain ⟨r, rfl⟩ := switchToCompoundingValidator_steps h
      have ⟨_, h⟩ := queueExcessActiveBalance_writes r.queuedOk
      exact .trans (.of_set (getValidator_eq_ok_iff.mp r.validatorOk)
        (validatorUpdated_setValidator r.switchedOk) rfl fun _ => rfl)
        (show NonSlashingStep _ r.queued from h ▸ .of_unchanged)
    · obtain ⟨r, rfl⟩ := queueConsolidation_steps h
      have p := validatorUpdated_setValidator r.writtenOk
      exact .trans (.of_set a.sourceAt ⟨.trans (t := r.churn.result.1) churnMono_of_unchanged p.1,
        p.2⟩ rfl fun h => absurd a.sourceStays h) .of_unchanged

private theorem NonSlashingStep.of_deposit {d : Deposit}
    (ok : processDeposit Config.mainnet checks s d = .ok t) : NonSlashingStep s t := by
  have ⟨_, _, n, _, h⟩ := processDeposit_ok ok
  refine .trans (t := { s with eth1DepositIndex := n }) .of_unchanged ?_
  rcases applyDeposit_cases h with h | ⟨_, _, _, rfl | ⟨-, a⟩, -, rfl⟩ | ⟨_, h⟩
  · exact h ▸ .of_unchanged
  · exact .of_unchanged
  · exact .trans (.of_add a) .of_unchanged
  · rcases applyPendingDeposit_cases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact h ▸ .of_unchanged
    · exact .of_unchanged (registryUnchanged_of_setBalance (increaseBalance_ok h))
    · exact .of_add h

private theorem NonSlashingStep.of_attest (e : ElectraFulu f f) {a : Attestation .mainnet f}
    {p : Slot} (ok : processAttestation Config.mainnet checks s p a = .ok t) :
    NonSlashingStep s t := by
  rw [processAttestation_of_altair (Nat.le_trans (by decide) e.1)] at ok
  obtain ⟨r, rfl⟩ := processAttestationAltair_steps ok
  rw [r.result_writes]
  exact .of_unchanged (.trans (t := r.raised)
    (.trans (setEpochParticipation_eq .. ▸ .refl _)
      (registryUnchanged_of_setBalance (increaseBalance_ok r.raisedOk))) (.refl _))

private theorem registryUnchanged_of_input (g : f < .glamsterdam)
    {E : ExecutionEngine .mainnet f} {b : BeaconBlock .mainnet f}
    (h : OperationsInput Config.mainnet checks E s b t) : RegistryUnchanged s t := by
  refine h.step_of RegistryUnchanged .refl .trans (fun g' _ => absurd g' (Nat.not_le.mpr g))
    (fun h => ?_) (fun _ h => processBlockExecution_of_writes RegistryUnchanged (.refl _) .trans
      (fun ok => ?_) (fun _ _ => .refl _) h) (fun h => ?_) (fun h => ?_)
  · obtain ⟨_, _, rfl⟩ := processBlockHeader_eq h
    exact .refl _
  · refine processWithdrawals_of RegistryUnchanged (.refl _) (fun _ h => ?_) ok
    apply applyExpectedWithdrawals_of_setters RegistryUnchanged .refl .trans
      (fun h => by rw [applyWithdrawal_eq h]; exact .refl _) _ _ _ _ _ _ h
    all_goals exact fun _ _ => .refl _
  · obtain ⟨_, rfl⟩ := processRandao_eq h
    exact .refl _
  · have ⟨_, _, r⟩ := processEth1Data_eq h
    exact r ▸ .refl _

/-- The weights of the slashed members, plus the churn budget left through `horizon`. -/
private def potential (horizon : ℕ) (members : Finset ℕ) (weight : ℕ → ℕ)
    (s : BeaconState .mainnet f) : ℕ :=
  ∑ i ∈ members, (if slashedAt s i then weight i else 0) + churnBudget horizon s

/-- The potential never grows if each newly slashed member had no exit and exits by `horizon`.

Each also weighs its effective balance before the slashing. -/
private def PotentialLaw (s : BeaconState .mainnet f) (t : BeaconState .mainnet g) : Prop :=
  ∀ horizon (members : Finset ℕ) weight,
    (∀ i ∈ members, slashedAt s i = false → slashedAt t i = true →
      exitEpochAt s i = FAR_FUTURE_EPOCH ∧ (exitEpochAt t i).toNat ≤ horizon ∧
        weight i = effectiveBalanceAt s i) →
    potential horizon members weight t ≤ potential horizon members weight s

/-- Either the slashings vector is unchanged or some validator became newly slashed. -/
private def SlashingsOrNewSlashed (s t : BeaconState .mainnet f) : Prop :=
  t.slashings = s.slashings ∨ ∃ i, slashedAt s i = false ∧ slashedAt t i = true

/-- The potential never grows, balances and set exits stay, and new slashings get an exit. -/
private structure SlashingStep (s t : BeaconState .mainnet f) : Prop where
  law : PotentialLaw s t
  slashings : SlashingsOrNewSlashed s t
  fields : ∀ i, effectiveBalanceAt t i = effectiveBalanceAt s i ∧
    (exitEpochAt s i ≠ FAR_FUTURE_EPOCH → exitEpochAt t i = exitEpochAt s i) ∧
    (slashedAt t i = slashedAt s i ∧ exitEpochAt t i = exitEpochAt s i ∨
      slashedAt t i = true ∧ exitEpochAt t i ≠ FAR_FUTURE_EPOCH)

private theorem SlashingStep.refl (s : BeaconState .mainnet f) : SlashingStep s s :=
  ⟨fun _ _ _ _ => Nat.le_refl _, .inl rfl, fun _ => by simp⟩

private theorem SlashingStep.trans (a : SlashingStep s t) (b : SlashingStep t u) :
    SlashingStep s u := by
  have c := a.fields
  have d := b.fields
  refine ⟨fun horizon S W h => Nat.le_trans (b.law horizon S W fun i m => by grind [h i m])
    (a.law horizon S W fun i m => by grind [h i m]),
    by grind [a.slashings, b.slashings, SlashingsOrNewSlashed], fun i => by grind⟩

private theorem SlashingStep.of_slash (e : ElectraFulu f f)
    (ok : slashValidator Config.mainnet s j = .ok t)
    (o : getValidator s j = .ok v) (n : isSlashableValidator v (getCurrentEpoch s) = true) :
    SlashingStep s t := by
  replace n : v.slashed = false := by simp_all [isSlashableValidator]
  replace o := getValidator_eq_ok_iff.mp o
  obtain ⟨r, rfl⟩ := slashValidator_ok ok
  have ⟨v', w, ⟨p', k⟩, o', _, q, z, y, p⟩ := initiateValidatorExit_spend e r.exitedOk
  cases o.symm.trans o'
  have m := validatorUpdated_setValidator r.markedOk
  have c := getValidator_eq_ok_iff.mp r.validatorOk
  rw [k, Array.getElem?_setIfInBounds, ite_eq_left rfl,
    ite_eq_left (Array.getElem?_eq_some_iff.mp o).1] at c
  cases c
  rw [r.result_eq_whistleblowerPaid_of_lt_gloas e.2]
  have h := (registryUnchanged_of_setBalance (decreaseBalance_ok r.loweredOk)).trans
    ((registryUnchanged_of_setBalance (increaseBalance_ok r.raisedOk)).trans
      (registryUnchanged_of_setBalance (increaseBalance_ok r.whistleblowerPaidOk)))
  have hBudget horizon : churnBudget horizon r.whistleblowerPaid ≤ churnBudget horizon r.exited :=
    Nat.le_trans ((churnMono_of_unchanged h.1).2 horizon) (m.1.2 horizon)
  have hVal (idx : ℕ) : r.whistleblowerPaid.validators.data[idx]? =
      if j.toNat = idx then
        some { r.validator with
          slashed := true
          withdrawableEpoch := max r.validator.withdrawableEpoch r.withdrawable }
      else s.validators.data[idx]? := by
    have l := (Array.getElem?_eq_some_iff.mp o).1
    rw [h.2.trans m.2, k]
    simp only [Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
    split <;> simp_all
  generalize r.whistleblowerPaid = t at *
  generalize j.toNat = J at *
  have a : slashedAt s J = false ∧ exitEpochAt s J = v.exitEpoch ∧
      effectiveBalanceAt s J = v.effectiveBalance.toNat := by
    simp [slashedAt, slashedFlagAt, exitEpochAt, effectiveBalanceAt, o, n]
  have b : slashedAt t J = true ∧ exitEpochAt t J = r.validator.exitEpoch ∧
      effectiveBalanceAt t J = v.effectiveBalance.toNat := by
    simp [slashedAt, slashedFlagAt, exitEpochAt, effectiveBalanceAt, hVal, q]
  have ne idx (hNe : J ≠ idx) :
      slashedAt t idx = slashedAt s idx ∧ exitEpochAt t idx = exitEpochAt s idx ∧
        effectiveBalanceAt t idx = effectiveBalanceAt s idx := by
    simp [slashedAt, slashedFlagAt, exitEpochAt, effectiveBalanceAt, hVal, hNe]
  refine ⟨fun horizon S W h => ?_, .inr ⟨_, a.1, b.1⟩, fun idx => ?_⟩
  · have kSum : ∑ i ∈ S, (if slashedAt t i then W i else 0) ≤
        ∑ i ∈ S, ((if slashedAt s i then W i else 0) + if J = i then W i else 0) :=
      Finset.sum_le_sum fun i _ => by grind [ne i]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at kSum
    have hB := hBudget horizon
    unfold potential
    split at kSum
    · have h := h _ ‹_› a.1 b.1
      have := p (a.2.1 ▸ h.1) horizon
      rw [ite_eq_left (b.2.1 ▸ h.2.1)] at this
      omega
    · have := p'.2 horizon
      omega
  · grind [ne idx]

private theorem processBlock_potentialLaw (e : ElectraFulu f f)
    {E : ExecutionEngine .mainnet f} {b : BeaconBlock .mainnet f}
    (ok : processBlock Config.mainnet checks E s b = .ok t) :
    PotentialLaw s t ∧ SlashingsOrNewSlashed s t := by
  have ⟨x, y, _, _, _, p, ⟨z, q, a⟩, c⟩ := processBlock_parts_of RegistryUnchanged
    (fun x y => ∃ z, SlashingStep x z ∧ NonSlashingStep z y) RegistryUnchanged
    (registryUnchanged_of_input e.2) (fun ok => by
      have ⟨_, b, _, p, q, h, r⟩ := processOperations_folds_of NonSlashingStep .refl .trans
        .of_deposit (fun h => .of_exit e (processVoluntaryExit_initiates h))
        (fun h => by
          obtain ⟨r, rfl⟩ := processBlsToExecutionChange_ok h
          exact .of_set (getValidator_eq_ok_iff.mp r.validatorOk)
            (validatorUpdated_setValidator r.nextOk) rfl fun _ => rfl) .of_requests ok
      refine ⟨b, .trans (foldlM_ok_rel SlashingStep .refl .trans (fun _ _ _ h => ?_) p)
        (foldlM_ok_rel SlashingStep .refl .trans (fun _ _ _ h => ?_) q),
        .trans (foldlM_ok_rel NonSlashingStep .refl .trans (fun _ _ _ => .of_attest e) h) r⟩
      · have ⟨r, _⟩ := processProposerSlashing_steps h
        exact .of_slash e (slashValidator_of_processProposerSlashing h) r.proposerOk r.slashable
      · exact foldlM_slashIfSlashable_rel SlashingStep .refl .trans
          (fun o n h => .of_slash e h o n)
          (foldlM_slashIfSlashable_of_processAttesterSlashing h)) .refl (fun h => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq h
      exact .refl _) ok
  replace a := a.trans (.of_unchanged c)
  have hPre i : slashedAt x i = slashedAt s i ∧ exitEpochAt x i = exitEpochAt s i ∧
      effectiveBalanceAt x i = effectiveBalanceAt s i := by
    simp [slashedAt, slashedFlagAt, exitEpochAt, effectiveBalanceAt, p.2]
  have hPost i := a.fixed i
  refine ⟨fun horizon S W k => ?_, ?_⟩
  · have hLaw := q.law horizon S W fun i m => by grind [k i m, q.fields i]
    have := (churnMono_of_unchanged p.1).2 horizon
    have := a.budgetLe horizon
    simp only [potential, (hPre _).1, (hPost _).1] at *
    omega
  · unfold SlashingsOrNewSlashed
    grind [q.slashings, a.slashingsEq, p.1.1, SlashingsOrNewSlashed]

private theorem processRegistryUpdates_nonSlashing (e : ElectraFulu f f)
    (ok : processRegistryUpdates Config.mainnet s = .ok t) : NonSlashingStep s t :=
  processRegistryUpdates_invariant_of_electra e.1 (NonSlashingStep s) (fun _ _ a j b p ok =>
    p.trans (by
      simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
      have ⟨_, o, ok⟩ := ok
      replace o := getValidatorAt_eq_ok_iff.mp o
      split at ok
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        have ⟨_, _, ok⟩ := ok
        exact .of_set o (validatorUpdated_setValidatorAt ok) rfl fun _ => rfl
      split at ok
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        have ⟨_, _, ok⟩ := ok
        exact .of_exit e ok
      split at ok
      · exact .of_set o (validatorUpdated_setValidatorAt (liftAccessor_ok.mp ok)) rfl fun _ => rfl
      · cases ok
        exact .of_unchanged)) (.refl _) ok

private theorem edge_churnBudget_le {k : EpochStage} (e : ElectraFulu f f)
    (ok : Edge Config.mainnet checks k s t) : churnBudget horizon t ≤ churnBudget horizon s := by
  by_cases r : k = .registry
  · subst r
    exact (processRegistryUpdates_nonSlashing e ok).budgetLe horizon
  · simp [churnBudget, currentEpochNat, getCurrentEpoch, ok.exitQueue r, ok.slot_eq, e.1]

private theorem churnBudget_slot_succ_le {nextSlot : Slot}
    (h : nextSlot.toNat = s.slot.toNat + 1) :
    churnBudget horizon { s with slot := nextSlot } ≤ churnBudget horizon s := by
  have k : currentEpochNat s ≤ currentEpochNat { s with slot := nextSlot } := by
    simp only [currentEpochNat, getCurrentEpoch_toNat, h]
    exact Nat.div_le_div_right (by omega)
  unfold churnBudget
  generalize currentEpochNat _ = a at *
  generalize currentEpochNat _ = b at *
  grind

private theorem processUpgrades_churnMono (e : ElectraFulu x.1 y.1)
    (ok : processUpgrades Config.mainnet checks x = .ok y) : ChurnMono x.2 y.2 := by
  refine (processUpgrades_induction
    (property := fun z : ForkedBeaconState .mainnet =>
      z.1 < .glamsterdam → .pectra ≤ z.1 ∧ ChurnMono x.2 z.2)
    (fun {p q} held ok g => ?_) (fun _ => ⟨e.1, rfl, fun _ => Nat.le_refl _⟩) ok e.2).2
  have ⟨a, c, b⟩ := held (Nat.lt_trans q.2 g)
  have ⟨f, s⟩ := p
  cases f
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure_eq_ok, Except.ok.injEq] at ok
    obtain ⟨_, ok, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure_eq_ok, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact ⟨show Fork.pectra ≤ .fusaka by decide, c, b⟩
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure_eq_ok, Except.ok.injEq] at ok
    obtain ⟨_, ok, rfl⟩ := ok
    exact absurd g (by dsimp only; decide)
  all_goals first
    | (simp only [upgradeNext] at ok; cases ok; done)
    | exact absurd a (by simp; decide)

/-- The slashings vector and the slot are unchanged. -/
private def SlashingsSlotUnchanged (s t : BeaconState .mainnet f) : Prop :=
  t.slashings = s.slashings ∧ t.slot = s.slot

private theorem epochTrace_slashingsSlotUnchanged (e : ElectraFulu f f) {l : List EpochStage}
    (n : .slashingsReset ∉ l) (r : EpochTrace (action Config.mainnet checks) l s t) :
    SlashingsSlotUnchanged s t :=
  r.transport SlashingsSlotUnchanged (fun _ => ⟨rfl, rfl⟩)
    (fun a b => ⟨b.1.trans a.1, b.2.trans a.2⟩) fun k m _ _ ok => by
      have ok := EpochStage.action_cases.mp ok
      refine ⟨?_, ok.slot_eq⟩
      by_cases h : k = .history
      · subst h
        obtain ⟨_, _, k⟩ := processHistoricalSummariesUpdate_eq
          (by simpa [Edge, show Fork.shapella ≤ f from Nat.le_trans (by decide) e.1] using ok)
        split at k
        on_goal 1 => obtain ⟨_, _, _, _, _, k⟩ := k
        all_goals exact congrArg (·.slashings) k
      · exact (ok.slashingsHistory ⟨ne_of_mem_of_not_mem m n, h⟩).1

/-- Entries of the slashings vector for epochs strictly after `E` up to the current epoch are 0. -/
private def SlashingsZeroAfter (E : ℕ) (s : BeaconState .mainnet f) : Prop :=
  ∀ k, E < k → k ≤ currentEpochNat s → s.slashings.elements.toList[k % 8192]? = some 0

private theorem advanceSlotAcross_budget_and_zero (e : ElectraFulu x.1 y.1)
    (ok : advanceSlotAcross Config.mainnet checks x = .ok y) :
    (∀ horizon, churnBudget horizon y.2 ≤ churnBudget horizon x.2) ∧
      (SlashingsZeroAfter E x.2 → SlashingsZeroAfter E y.2) := by
  have ⟨f, s⟩ := x
  have ⟨t, sO, uO⟩ := bind_ok_iff.mp ok
  obtain ⟨r, rfl⟩ := advanceSlot_steps sO
  have g : ElectraFulu f f := ⟨e.1, Nat.lt_of_le_of_lt (processUpgrades_fork_le uO) e.2⟩
  have ⟨q, p⟩ := processUpgrades_churnMono (x := ⟨f, r.result⟩) e uO
  have ⟨w, hc⟩ := processSlot_ok r.cachedOk
  have c : RegistryUnchanged s r.cached := hc ▸ .refl _
  have a : currentEpochNat y.2 = r.next.toNat / 32 :=
    (getCurrentEpoch_toNat _).trans (by rw [processUpgrades_slot uO]; rfl)
  have b : currentEpochNat s = s.slot.toNat / 32 := getCurrentEpoch_toNat s
  have n : _ = s.slot.toNat + 1 := r.next_toNat
  have hMod {n : UInt64} : (n % 32).toNat = n.toNat % 32 := UInt64.toNat_mod ..
  have hEpoch : ((∀ horizon, churnBudget horizon r.epoched ≤ churnBudget horizon r.cached) ∧
      r.epoched.slot = r.cached.slot) ∧ (SlashingsZeroAfter E s →
      ∀ k, E < k → k ≤ currentEpochNat y.2 →
        r.epoched.slashings.elements.toList[k % 8192]? = some 0) := by
    rcases processEpochIfLastSlot_cases r.epochedOk with ⟨d, o⟩ | ⟨d, o⟩
    · refine ⟨(processEpoch_trace o).transport
        (fun (s t : BeaconState .mainnet f) =>
          (∀ horizon, churnBudget horizon t ≤ churnBudget horizon s) ∧ t.slot = s.slot)
        (fun _ => ⟨fun _ => Nat.le_refl _, rfl⟩)
        (fun a b => ⟨fun horizon => Nat.le_trans (b.1 horizon) (a.1 horizon), b.2.trans a.2⟩)
        fun _ _ _ _ ok =>
          ⟨fun _ => edge_churnBudget_le g (EpochStage.action_cases.mp ok),
            (EpochStage.action_cases.mp ok).slot_eq⟩, fun z k l h => ?_⟩
      have ⟨u, v, t1, o, t2⟩ := processEpoch_cut .slashingsReset o
      have ⟨p1, p2⟩ := epochTrace_slashingsSlotUnchanged g (by decide) t1
      obtain ⟨N, S, n1, n2, rfl⟩ := processSlashingsReset_eq (EpochStage.action_cases.mp o)
      rw [writeCircularRooted_of_ne_zero _ _ _ (by decide)] at n2
      cases n2
      rw [getCurrentEpoch_toNat, p2, c.1.2.1] at n1
      change _ = s.slot.toNat / 32 + 1 at n1
      have d : _ = 0 := hMod.symm.trans (congrArg UInt64.toNat d)
      rw [(epochTrace_slashingsSlotUnchanged g (by decide) t2).1]
      simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toList_set, List.getElem?_set,
        show (N % Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR).toNat = N.toNat % 8192 from
          UInt64.toNat_mod ..]
      split
      · rw [ite_eq_left]
        simpa using! Nat.mod_lt _ (by decide)
      · have : k ≠ N.toNat := fun h => ‹¬ _› (by rw [h])
        rw [p1, c.1.1]
        exact z k l (by omega)
    · refine ⟨⟨fun horizon => by rw [o], by rw [o]⟩, fun z k l h => ?_⟩
      have : r.next.toNat % 32 ≠ 0 := fun h => d (UInt64.toNat_inj.mp (hMod.trans h))
      rw [o, c.1.1]
      exact z k l (by omega)
  exact ⟨fun horizon => Nat.le_trans (p horizon) (Nat.le_trans (churnBudget_slot_succ_le (by
      rw [n, hEpoch.1.2, c.1.2.1])) (Nat.le_trans (hEpoch.1.1 horizon)
        ((churnMono_of_unchanged c.1).2 horizon))),
    fun z k l h => by rw [q]; exact hEpoch.2 z k l h⟩

private theorem foldlM_addChecked_zero :
    ∀ l : List Gwei, (∀ x ∈ l, x = 0) → l.foldlM Uint64.addChecked 0 = .ok 0
  | [], _ => rfl
  | a :: l, h => by
      rw [h a (by simp), List.foldlM_cons]
      exact foldlM_addChecked_zero l fun x m => h x (by simp [m])

/-- A correlation penalty needs a nonzero slashings entry and withdrawal within 4,096 epochs. -/
private theorem processSlashings_pays (e : ElectraFulu f f) (ix : s.RegistryIndexable)
    (ok : processSlashings s = .ok t) (n : t.balances.data[i]? ≠ s.balances.data[i]?) :
    (∃ x ∈ s.slashings.elements.toList, x ≠ 0) ∧
      ∃ v, s.validators.data[i]? = some v ∧ v.slashed = true ∧
        v.withdrawableEpoch.toNat ≤ currentEpochNat s + 4096 := by
  have ⟨T, S, _, h, f⟩ := processSlashings_balances_of_electra e.1 ix ok
  have l : i < s.validators.data.size := by
    by_contra l
    exact n ((f i).2 (by omega))
  have ⟨v, a, b⟩ := (f i).1 l
  rw [b] at n
  have d : SlashingPenaltyDue .mainnet (getCurrentEpoch s) v := by
    by_contra d
    simp [d] at n
  refine ⟨?_, v, a, d.1, d.2 ▸ Nat.mod_le ..⟩
  by_contra z
  cases h.symm.trans (show slashingsSum s = .ok 0 by
    rw [slashingsSum, foldlM_addChecked_zero _ (by simpa using z)]
    rfl)
  apply n
  cases s.balances.data[i]? with
  | none => rfl
  | some b =>
    have m :
        min (0 * (parameters Preset.mainnet ‹Fork›).PROPORTIONAL_SLASHING_MULTIPLIER) T = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_min]
      simp
    simp only [Option.map_some, m]
    split <;> simp +contextual [Uint64.saturatingSub, eq_comm]

private theorem slashings_all_zero_of_full_window (z : SlashingsZeroAfter E s)
    (h : E + 8192 ≤ currentEpochNat s) : ∀ x ∈ s.slashings.elements.toList, x = 0 := by
  intro x m
  obtain ⟨j, l, rfl⟩ := List.getElem_of_mem m
  have k : j < 8192 := by simpa using! l
  have := z (E + 1 + (j + 8192 - (E + 1) % 8192) % 8192) (by omega) (by omega)
  simpa [show (E + 1 + (j + 8192 - (E + 1) % 8192) % 8192) % 8192 = j by omega,
    show j < Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat from k] using this

/-- An exiting validator is withdrawable the 256-epoch Phase 0 delay after its exit, or later. -/
private def ExitWithdrawableDelay (s : BeaconState .mainnet f) : Prop :=
  ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch.toNat + 256 ≤ v.withdrawableEpoch.toNat

/-- Slash flags and assigned exits stay, and indexability and the withdrawal delay persist. -/
private def PreSlashingsInv (s t : BeaconState .mainnet f) : Prop :=
  (∀ i, slashedAt t i = slashedAt s i ∧
    (exitEpochAt s i ≠ FAR_FUTURE_EPOCH → exitEpochAt t i = exitEpochAt s i)) ∧
  (s.RegistryIndexable → t.RegistryIndexable) ∧
  (ExitWithdrawableDelay s → ExitWithdrawableDelay t)

private theorem epochTrace_preSlashingsInv (e : ElectraFulu f f)
    (r : EpochTrace (action Config.mainnet checks) (stagesBefore .slashings) s t) :
    PreSlashingsInv s t :=
  r.transport PreSlashingsInv
    (fun _ => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, id, id⟩)
    (fun a b => ⟨by grind [a.1, b.1], b.2.1 ∘ a.2.1, b.2.2 ∘ a.2.2⟩)
    fun k m s t ok => by
      have ok := EpochStage.action_cases.mp ok
      refine ⟨fun i => ?_, ok.registryIndexable, ok.exit_withdrawable_delay⟩
      by_cases h : k = .registry
      · subst h
        exact (processRegistryUpdates_nonSlashing e ok).fixed i
      · simp [slashedAt, slashedFlagAt, exitEpochAt, ok.validators_eq
          ⟨h, ne_of_mem_of_not_mem m (by decide), ne_of_mem_of_not_mem m (by decide)⟩]

/-- A penalty paid from `z` means a slashed validator with an exit within 3,840 epochs of `z`.

If the vector is zero after epoch `E`, then `z` is also before `E + 8192`. -/
private theorem penalty_due_bounds
    -- A run from genesis reaches `z`, at a fork from Electra to before Gloas.
    (gen : Genesis Config.mainnet checks o) (r : Run Config.mainnet checks o z)
    (e : ElectraFulu z.1 z.1)
    -- From `z`, the epoch stages through slashings change the balance of `i`.
    (h : ∃ c s t, processSlot z.2 = .ok c ∧
      EpochTrace (action Config.mainnet checks) (stagesBefore .slashings) c s ∧
      processSlashings s = .ok t ∧ t.balances.data[i]? ≠ s.balances.data[i]?) :
    -- Validator `i` is slashed and exits within 3,840 epochs of `z`.
    slashedAt z.2 i = true ∧ exitEpochAt z.2 i ≠ FAR_FUTURE_EPOCH ∧
      (exitEpochAt z.2 i).toNat ≤ currentEpochNat z.2 + 3840 ∧
      -- If the vector is zero after `E`, then `z` comes before `E + 8192`.
      (SlashingsZeroAfter E z.2 → currentEpochNat z.2 < E + 8192) := by
  have ⟨c, s, t, a, b, o, n⟩ := h
  obtain ⟨w, rfl⟩ := processSlot_ok a
  have ⟨p1, p2, p3⟩ := epochTrace_preSlashingsInv e b
  have ⟨q1, q2⟩ := epochTrace_slashingsSlotUnchanged e (by decide) b
  have ⟨⟨x, x1, x2⟩, v, v1, v2, v3⟩ :=
    processSlashings_pays e (p2 (r.invariant gen.invariant).registryIndexable) o n
  have k : slashedAt z.2 i = true :=
    (p1 i).1.symm.trans (by simp [slashedAt, slashedFlagAt, v1, v2])
  have k' : exitEpochAt z.2 i ≠ FAR_FUTURE_EPOCH := by
    have q := run_slashed_exit_assigned r gen .mainnet (by decide) i
    unfold slashedAt slashedFlagAt exitEpochAt at *
    cases h : z.2.validators.data[i]? <;> simp_all
  have q : exitEpochAt z.2 i = v.exitEpoch := ((p1 i).2 k').symm.trans (by simp [exitEpochAt, v1])
  have es : currentEpochNat s = currentEpochNat z.2 := by
    simp [currentEpochNat, getCurrentEpoch, q2]
  refine ⟨k, k', ?_, fun hZero => ?_⟩
  · have := p3 (r.exit_withdrawable_delay gen) i v v1 (q ▸ k')
    rw [q]
    omega
  · by_contra h
    exact x2 (slashings_all_zero_of_full_window hZero (by omega) x (q1 ▸ x1))

private theorem run_persistence (i : ℕ) (r : Run Config.mainnet checks x y) :
    x.fork ≤ y.fork ∧ currentEpochNat x.2 ≤ currentEpochNat y.2 ∧
      (slashedAt x.2 i = true → slashedAt y.2 i = true) ∧
      (exitEpochAt x.2 i ≠ FAR_FUTURE_EPOCH → exitEpochAt y.2 i = exitEpochAt x.2 i) := by
  refine ⟨fork_le_of_chainSteps r.chainSteps,
    UInt64.le_iff_toNat_le.mp (EthLib.Consensus.Internal.CapStep.run r .mainnet).1.forward, ?_⟩
  have a := r.registryLifecycle.validators i
  have b := r.slashedPersistence i
  unfold slashedAt slashedFlagAt exitEpochAt
  cases k : x.2.validators.data[i]? with
  | none => simp
  | some v =>
    obtain ⟨w, a, c⟩ := a v k
    simpa [a] using ⟨by simpa [a] using b v k, c.exitEpoch⟩

private theorem run_fork_le (r : Run Config.mainnet checks x y) : x.1 ≤ y.1 :=
  fork_le_of_chainSteps r.chainSteps

private theorem step_slashed_assigns_exit (st : Step Config.mainnet checks x y)
    (a : slashedAt x.2 i = false) (b : slashedAt y.2 i = true) :
    exitEpochAt y.2 i ≠ FAR_FUTURE_EPOCH := by
  have q := (EthLib.Consensus.Internal.CapStep.run (Run.nil.snoc st) .mainnet).1
  unfold slashedAt slashedFlagAt exitEpochAt at *
  cases k : y.2.validators.data[i]? with
  | none => simp [k] at b
  | some w =>
    simp only [k, Option.map_some, Option.getD_some] at b ⊢
    cases j : x.2.validators.data[i]? with
    | none => exact q.appended (by decide) i w (by simpa using j) k b
    | some v => exact ((q.withdrawal i v w j k).2 (by decide)
        (by simpa [slashedAt, slashedFlagAt, j] using a) b).1

private theorem step_potential_and_zero (st : Step Config.mainnet checks x y)
    (e : ElectraFulu x.1 y.1) :
    PotentialLaw x.2 y.2 ∧
      ((∀ i, slashedAt y.2 i = true → slashedAt x.2 i = true) →
        SlashingsZeroAfter E x.2 → SlashingsZeroAfter E y.2) := by
  cases st with
  | slot ok =>
    have ⟨a, b⟩ := advanceSlotAcross_budget_and_zero (E := E) e ok
    exact ⟨fun horizon S W _ => by
      simp only [potential,
        show ∀ i, slashedAt y.2 i = slashedAt x.2 i from slashedFlagAt_advanceSlotAcross ok]
      exact Nat.add_le_add_left (a horizon) _, fun _ => b⟩
  | block _ b _ ok =>
    obtain ⟨r, rfl⟩ := applySignedBlock_steps ok
    have ⟨l, q⟩ := processBlock_potentialLaw e r.processedOk
    refine ⟨l, fun h z => ?_⟩
    rcases q with c | ⟨i, a, b⟩
    · intro k l l'
      rw [c]
      exact z k l (Nat.le_trans l' (congrArg (fun s => (computeEpochAtSlot .mainnet s).toNat)
        (frame_processBlock r.processedOk).slot).le)
    · grind

/-- A step of the run slashes validator `i`, which had no exit epoch and effective balance `w`. -/
private def NewlySlashedIn (r : Run Config.mainnet checks x y) (i w : ℕ) : Prop :=
  ∃ (u v : ForkedBeaconState .mainnet) (st : Step Config.mainnet checks u v), r.Contains st ∧
    slashedAt u.2 i = false ∧ exitEpochAt u.2 i = FAR_FUTURE_EPOCH ∧
    slashedAt v.2 i = true ∧ w = effectiveBalanceAt u.2 i

private theorem NewlySlashedIn.endpoints {w} (h : NewlySlashedIn r i w) :
    slashedAt x.2 i = false ∧ slashedAt y.2 i = true ∧ exitEpochAt y.2 i ≠ FAR_FUTURE_EPOCH := by
  have ⟨u, v, st, c, a, _, b, _⟩ := h
  have ⟨q', q, _⟩ := r.contains_split st c
  have k := run_persistence i q
  have l := run_persistence i (Run.nil.snoc st)
  grind [run_persistence i q', step_slashed_assigns_exit st a b]

private theorem run_potential_le (r : Run Config.mainnet checks x y) (e : ElectraFulu x.1 y.1)
    (W : ℕ → ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, slashedAt y.2 i = true →
      NewlySlashedIn r i (W i) ∧ (exitEpochAt y.2 i).toNat ≤ horizon) :
    potential horizon S W y.2 ≤ potential horizon S W x.2 := by
  induction r with
  | nil => exact Nat.le_refl _
  | @snoc m n r st ih =>
    have k i := run_persistence i (Run.nil.snoc st)
    have l := Nat.lt_of_le_of_lt (k 0).1 e.2
    have j i (q : i ∈ S) (a : slashedAt n.2 i = true) :
        slashedAt m.2 i = true ∧ NewlySlashedIn r i (W i) ∨
        slashedAt m.2 i = false ∧ exitEpochAt m.2 i = FAR_FUTURE_EPOCH ∧
          W i = effectiveBalanceAt m.2 i := by
      have ⟨u, v, st', c, d⟩ := (h i q a).1
      cases c with
      | last => grind
      | earlier c => exact .inl ⟨(NewlySlashedIn.endpoints ⟨u, v, st', c, d⟩).2.1,
          u, v, st', c, d⟩
    refine Nat.le_trans
      ((step_potential_and_zero (E := 0) st ⟨Nat.le_trans e.1 (run_fork_le r), e.2⟩).1
        horizon S W fun i q a b => ?_)
      (ih ⟨e.1, l⟩ fun i q a => ?_)
    · grind [j i q b, h i q b]
    · have b := (k i).2.2.1 a
      have c := (j i q b).resolve_right (by simp [a])
      exact ⟨c.2, (k i).2.2.2 (c.2.endpoints).2.2 ▸ (h i q b).2⟩

private theorem run_slashingsZeroAfter (r : Run Config.mainnet checks m y) (e : ElectraFulu m.1 y.1)
    (q : ∀ i, slashedAt y.2 i = true → slashedAt m.2 i = true) :
    SlashingsZeroAfter (currentEpochNat m.2) y.2 := by
  induction r with
  | nil => exact fun k a b => absurd a (by omega)
  | @snoc a b r st ih =>
    have k i := run_persistence i (Run.nil.snoc st)
    have l := Nat.lt_of_le_of_lt (k 0).1 e.2
    exact (step_potential_and_zero st ⟨Nat.le_trans e.1 (run_fork_le r), e.2⟩).2
      (fun i h => (run_persistence _ r).2.2.1 (q i h))
      (ih ⟨e.1, l⟩ fun i h => q i ((k i).2.2.1 h))

end Helpers

public section

open Classical in
/-- Newly slashed stake that exits by an epoch weighs at most 256 ETH per epoch up to it.

The run goes from Electra to before Gloas on mainnet, where 256 ETH caps the exit churn.

The epochs count from 5 after the window starts, plus one for the churn carried in. -/
theorem newlySlashedStake_exitBy_le {checks : SignatureChecks}
    -- The genesis state, and the states at the start and at the end of the slashing window.
    {genesisState windowStart windowEnd : ForkedBeaconState .mainnet}
    -- The genesis state satisfies the mainnet genesis predicate.
    (genesis : Genesis .mainnet checks genesisState)
    -- Prefix run from genesis to the start of the slashing window.
    (before : Run .mainnet checks genesisState windowStart)
    -- Slashing window run from `windowStart` to `windowEnd`.
    (attack : Run .mainnet checks windowStart windowEnd)
    -- The slashing window begins at or after Electra.
    (electra : .pectra ≤ windowStart.fork)
    -- The slashing window ends before Gloas.
    (beforeGloas : windowEnd.fork < .glamsterdam)
    -- Validators newly slashed during the window, and their effective balances then.
    (slashedSet : Finset ℕ) (weight : ℕ → ℕ)
    -- Each validator in the set is newly slashed during the window with no prior exit epoch.
    (newlySlashed : ∀ i ∈ slashedSet, ∃ a b, ∃ (st : Step .mainnet checks a b) (v : Validator),
      attack.Contains st ∧ a.state.validators.data[i]? = some v ∧ v.slashed = false ∧
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ weight i = v.effectiveBalance.toNat ∧
      slashedFlagAt b.state i = some true)
    -- The last exit epoch counted.
    (horizon : ℕ) :
    -- The members that exit by `horizon` at the end of the window weigh at most the churn.
    ∑ i ∈ slashedSet with ∃ v, windowEnd.state.validators.data[i]? = some v ∧
        v.exitEpoch.toNat ≤ horizon, weight i ≤
      -- The Electra beacon chain specification caps the churn at 256 ETH on mainnet.
      256 * 10 ^ 9 * (horizon - ((getCurrentEpoch windowStart.state).toNat + 3)) := by
  have hHit i (m : i ∈ slashedSet) : NewlySlashedIn attack i (weight i) := by
    have ⟨a, b, st, v, c, h, p, q, r, k⟩ := newlySlashed i m
    exact ⟨a, b, st, c, by simp [slashedAt, slashedFlagAt, h, p], by simp [exitEpochAt, h, q],
      by simp [slashedAt, k], by simp [effectiveBalanceAt, h, r]⟩
  have hPot := run_potential_le (horizon := horizon) attack ⟨electra, beforeGloas⟩ weight
    (slashedSet.filter fun i => ∃ v, windowEnd.state.validators.data[i]? = some v ∧
      v.exitEpoch.toNat ≤ horizon) fun i h _ => by
      have ⟨h, v, found, le⟩ := Finset.mem_filter.mp h
      exact ⟨hHit i h, by simpa [exitEpochAt, found] using le⟩
  have hCarry := (DirectSafety.queueCarry_le_of_run before genesis .nil electra
    (Nat.lt_of_le_of_lt (run_fork_le attack) beforeGloas) electra 0 (fun _ h => by cases h)).1
  change _ ≤ 256000000000 at hCarry
  -- Exits start 5 epochs after the window starts, and the carried churn adds one epoch.
  have hBudgetStart : churnBudget horizon windowStart.2 ≤
      256 * 10 ^ 9 * (horizon - ((getCurrentEpoch windowStart.state).toNat + 3)) := by
    simp only [churnBudget, electra, ↓reduceDIte,
      show currentEpochNat windowStart.2 = (getCurrentEpoch windowStart.state).toNat from rfl]
    split <;> omega
  rw [potential, potential,
    Finset.sum_congr rfl fun i h => ite_eq_left (hHit i (Finset.mem_filter.mp h).1).endpoints.2.1,
    Finset.sum_congr rfl fun i h =>
      ite_eq_right (Bool.eq_false_iff.mp (hHit i (Finset.mem_filter.mp h).1).endpoints.1),
    Finset.sum_const_zero] at hPot
  change Finset.sum _ (fun i => weight i) + _ ≤ _ at hPot
  omega

/-- A validator that pays a correlation penalty exits by 12,031 epochs after the window's end.

The payment is from a state of the window or after it, up to before Gloas on mainnet.

No validator is newly slashed after the window.

So slashed validators that exit later pay none, whatever the length of the run. -/
theorem correlationPenalty_exitEpoch_le {checks : SignatureChecks}
    -- The genesis state, the states at the start and end of the slashing window, the end state.
    {genesisState windowStart windowEnd finalState : ForkedBeaconState .mainnet}
    -- The genesis state satisfies the mainnet genesis predicate.
    (genesis : Genesis .mainnet checks genesisState)
    -- Prefix run from genesis to the start of the slashing window.
    (before : Run .mainnet checks genesisState windowStart)
    -- Slashing window run from `windowStart` to `windowEnd`.
    (attack : Run .mainnet checks windowStart windowEnd)
    -- Suffix run after the slashing window.
    (after : Run .mainnet checks windowEnd finalState)
    -- The slashing window begins at or after Electra.
    (electra : .pectra ≤ windowStart.fork)
    -- The run finishes before Gloas.
    (beforeGloas : finalState.fork < .glamsterdam)
    -- No validator is newly slashed after the slashing window.
    (quiet : ∀ i, slashedFlagAt finalState.state i = some true →
      slashedFlagAt windowEnd.state i = some true)
    -- A state `z` on the window run or on the suffix run.
    {z : ForkedBeaconState .mainnet}
    -- The state `z` splits one of the two runs.
    (onRun : (∃ (a : Run .mainnet checks windowStart z) (b : Run .mainnet checks z windowEnd),
        attack = a.append b) ∨
      ∃ (a : Run .mainnet checks windowEnd z) (b : Run .mainnet checks z finalState),
        after = a.append b)
    -- As if the epoch ran from `z`, the stages through slashings change the balance of `i`.
    {i : ℕ} {cached beforeSlashings afterSlashings : BeaconState .mainnet z.fork}
    -- The slot processing of `z` succeeds.
    (slotOk : processSlot z.state = .ok cached)
    -- The epoch stages before slashings run from there.
    (stages : EpochTrace (action .mainnet checks) (stagesBefore .slashings) cached beforeSlashings)
    -- The slashings stage succeeds.
    (slashingsOk : processSlashings beforeSlashings = .ok afterSlashings)
    -- It changes the balance of validator `i`.
    (pays : afterSlashings.balances.data[i]? ≠ beforeSlashings.balances.data[i]?) :
    -- At the end of the window, validator `i` has an exit epoch by 12,031 epochs after it.
    ∃ v, windowEnd.state.validators.data[i]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      v.exitEpoch.toNat ≤ (getCurrentEpoch windowEnd.state).toNat + 12031 := by
  have hSlashedIff {y : ForkedBeaconState .mainnet} {i} :
      slashedFlagAt y.2 i = some true ↔ slashedAt y.2 i = true := by
    unfold slashedAt slashedFlagAt
    cases y.2.validators.data[i]? <;> simp
  have hEndLt := Nat.lt_of_le_of_lt (run_fork_le after) beforeGloas
  have hElectraEnd := Nat.le_trans electra (run_fork_le attack)
  have paid : ∃ c s t, processSlot z.2 = .ok c ∧
      EpochTrace (action Config.mainnet checks) (stagesBefore .slashings) c s ∧
      processSlashings s = .ok t ∧ t.balances.data[i]? ≠ s.balances.data[i]? :=
    ⟨cached, beforeSlashings, afterSlashings, slotOk, stages, slashingsOk, pays⟩
  suffices h : exitEpochAt windowEnd.2 i ≠ FAR_FUTURE_EPOCH ∧
      (exitEpochAt windowEnd.2 i).toNat ≤ currentEpochNat windowEnd.2 + 12031 by
    unfold exitEpochAt at h
    cases found : windowEnd.2.validators.data[i]? <;> simp_all [currentEpochNat]
  rcases onRun with ⟨a, b, -⟩ | ⟨a, b, -⟩
  -- Paid inside the window: the exit comes within 3,840 epochs, before the window ends.
  · have k := run_persistence i b
    have d := penalty_due_bounds (E := 0) genesis (before.append a)
      ⟨Nat.le_trans electra (run_fork_le a), Nat.lt_of_le_of_lt k.1 hEndLt⟩ paid
    rw [k.2.2.2 d.2.1]
    exact ⟨d.2.1, by have := k.2.1; omega⟩
  -- Paid after the window: the vector forgets the window 8,192 epochs after its end.
  --
  -- 3,840 is half of `EPOCHS_PER_SLASHINGS_VECTOR` less `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.
  · have pz := Nat.lt_of_le_of_lt (run_fork_le b) beforeGloas
    have k := run_persistence i a
    have d := penalty_due_bounds (E := currentEpochNat windowEnd.2) genesis
      ((before.append attack).append a) ⟨Nat.le_trans hElectraEnd k.1, pz⟩ paid
    have := d.2.2.2 (run_slashingsZeroAfter a ⟨hElectraEnd, pz⟩ fun i h =>
      hSlashedIff.mp (quiet i (hSlashedIff.mpr ((run_persistence i b).2.2.1 h))))
    -- The payer is slashed at the end of the window, so its exit is already set there.
    have slashedEnd : slashedAt windowEnd.2 i = true :=
      hSlashedIff.mp (quiet i (hSlashedIff.mpr ((run_persistence i b).2.2.1 d.1)))
    have assigned : exitEpochAt windowEnd.2 i ≠ FAR_FUTURE_EPOCH := by
      have q := run_slashed_exit_assigned (before.append attack) genesis .mainnet (by decide) i
      unfold slashedAt slashedFlagAt exitEpochAt at *
      cases h : windowEnd.2.validators.data[i]? <;> simp_all
    rw [k.2.2.2 assigned] at d
    exact ⟨assigned, by omega⟩

end

end EthLib.Consensus.DirectSafety
