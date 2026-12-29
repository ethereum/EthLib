module

public import EthLib.Consensus.Proofs.DirectSafety.GloasChurn
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Trace
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.SlashedExit
-- The registry stage preserves flags by the same laws as a full epoch.
import all EthLib.Consensus.Proofs.Transition.SlashedFlags
-- The block decomposition isolates both slashing folds, including after parent requests.
import all EthLib.Consensus.Proofs.Transition.Totality.SlashedBlock
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.SlashingsHistory
import EthLib.Consensus.Proofs.Transition.ValidatorStep
import Batteries.Data.UInt
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Mass slashing correlation-penalty escape

On Gloas, both queues bound the stake that pays after a first slashing with no prior exit.

On Electra and Fulu, the exit churn alone gives a bound.

Of 12 million ETH slashed in 225 epochs with no prior exit, at most 3,136,768 ETH can pay there.

That holds while no slashing follows the window.

The Electra exit churn and slashing rules follow the beacon chain specification and [EIP-7251].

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

private theorem epochTrace_slashingsSlotUnchanged (e : .pectra ≤ f) {l : List EpochStage}
    (n : .slashingsReset ∉ l) (r : EpochTrace (action Config.mainnet checks) l s t) :
    SlashingsSlotUnchanged s t :=
  r.transport SlashingsSlotUnchanged (fun _ => ⟨rfl, rfl⟩)
    (fun a b => ⟨b.1.trans a.1, b.2.trans a.2⟩) fun k m _ _ ok => by
      have ok := EpochStage.action_cases.mp ok
      refine ⟨?_, ok.slot_eq⟩
      by_cases h : k = .history
      · subst h
        obtain ⟨_, _, k⟩ := processHistoricalSummariesUpdate_eq
          (by simpa [Edge, show Fork.shapella ≤ f from Nat.le_trans (by decide) e] using ok)
        split at k
        on_goal 1 => obtain ⟨_, _, _, _, _, k⟩ := k
        all_goals exact congrArg (·.slashings) k
      · exact (ok.slashingsHistory ⟨ne_of_mem_of_not_mem m n, h⟩).1

/-- Entries of the slashings vector for epochs strictly after `E` up to the current epoch are 0. -/
private def SlashingsZeroAfter (E : ℕ) (s : BeaconState .mainnet f) : Prop :=
  ∀ k, E < k → k ≤ currentEpochNat s → s.slashings.elements.toList[k % 8192]? = some 0

/-- A slot keeps the entries after the window zero, clearing the next one at an epoch end. -/
private theorem advanceSlot_zero (e : .pectra ≤ f)
    (r : AdvanceSlotRun .mainnet checks s) (z : SlashingsZeroAfter E s) :
    SlashingsZeroAfter E r.result := by
  intro k l h
  have ⟨_, hc⟩ := processSlot_ok r.cachedOk
  have c : RegistryUnchanged s r.cached := hc ▸ .refl _
  have a : currentEpochNat r.result = r.next.toNat / 32 := getCurrentEpoch_toNat _
  have b : currentEpochNat s = s.slot.toNat / 32 := getCurrentEpoch_toNat s
  have n : _ = s.slot.toNat + 1 := r.next_toNat
  have hMod {n : UInt64} : (n % 32).toNat = n.toNat % 32 := UInt64.toNat_mod ..
  change r.epoched.slashings.elements.toList[k % 8192]? = some 0
  rcases processEpochIfLastSlot_cases r.epochedOk with ⟨d, o⟩ | ⟨d, o⟩
  · have ⟨u, v, t1, o, t2⟩ := processEpoch_cut .slashingsReset o
    have ⟨p1, p2⟩ := epochTrace_slashingsSlotUnchanged e (by decide) t1
    obtain ⟨N, S, n1, n2, rfl⟩ := processSlashingsReset_eq (EpochStage.action_cases.mp o)
    rw [writeCircularRooted_of_ne_zero _ _ _ (by decide)] at n2
    cases n2
    rw [getCurrentEpoch_toNat, p2, c.1.2.1] at n1
    change _ = s.slot.toNat / 32 + 1 at n1
    have d : _ = 0 := hMod.symm.trans (congrArg UInt64.toNat d)
    rw [(epochTrace_slashingsSlotUnchanged e (by decide) t2).1]
    simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toList_set, List.getElem?_set,
      show (N % Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR).toNat = N.toNat % 8192 from
        UInt64.toNat_mod ..]
    split
    · rw [ite_eq_left]
      simpa using! Nat.mod_lt _ (by decide)
    · have : k ≠ N.toNat := fun h => ‹¬ _› (by rw [h])
      rw [p1, c.1.1]
      exact z k l (by omega)
  · have : r.next.toNat % 32 ≠ 0 := fun h => d (UInt64.toNat_inj.mp (hMod.trans h))
    rw [o, c.1.1]
    exact z k l (by omega)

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
  have n : _ = s.slot.toNat + 1 := r.next_toNat
  have hEpoch : (∀ horizon, churnBudget horizon r.epoched ≤ churnBudget horizon r.cached) ∧
      r.epoched.slot = r.cached.slot := by
    rcases processEpochIfLastSlot_cases r.epochedOk with ⟨_, o⟩ | ⟨_, o⟩
    · exact (processEpoch_trace o).transport
        (fun (s t : BeaconState .mainnet f) =>
          (∀ horizon, churnBudget horizon t ≤ churnBudget horizon s) ∧ t.slot = s.slot)
        (fun _ => ⟨fun _ => Nat.le_refl _, rfl⟩)
        (fun a b => ⟨fun horizon => Nat.le_trans (b.1 horizon) (a.1 horizon), b.2.trans a.2⟩)
        fun _ _ _ _ ok =>
          ⟨fun _ => edge_churnBudget_le g (EpochStage.action_cases.mp ok),
            (EpochStage.action_cases.mp ok).slot_eq⟩
    · rw [o]
      exact ⟨fun _ => Nat.le_refl _, rfl⟩
  refine ⟨fun horizon => Nat.le_trans (p horizon) (Nat.le_trans (churnBudget_slot_succ_le (by
      rw [n, hEpoch.2, c.1.2.1])) (Nat.le_trans (hEpoch.1 horizon)
        ((churnMono_of_unchanged c.1).2 horizon))), ?_⟩
  intro z k l h
  rw [q]
  apply advanceSlot_zero e.1 r z k l
  simpa only [currentEpochNat, getCurrentEpoch, processUpgrades_slot uO] using h

private theorem foldlM_addChecked_zero :
    ∀ l : List Gwei, (∀ x ∈ l, x = 0) → l.foldlM Uint64.addChecked 0 = .ok 0
  | [], _ => rfl
  | a :: l, h => by
      rw [h a (by simp), List.foldlM_cons]
      exact foldlM_addChecked_zero l fun x m => h x (by simp [m])

/-- A correlation penalty needs a nonzero slashings entry and withdrawal within 4,096 epochs. -/
private theorem processSlashings_pays (e : .pectra ≤ f) (ix : s.RegistryIndexable)
    (ok : processSlashings s = .ok t) (n : t.balances.data[i]? ≠ s.balances.data[i]?) :
    (∃ x ∈ s.slashings.elements.toList, x ≠ 0) ∧
      ∃ v, s.validators.data[i]? = some v ∧ v.slashed = true ∧
        v.withdrawableEpoch.toNat ≤ currentEpochNat s + 4096 := by
  have ⟨T, S, _, h, f⟩ := processSlashings_balances_of_electra e ix ok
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

private theorem epochTrace_preSlashingsInv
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
        refine ⟨slashFlags_epochLaws.processRegistryUpdates ok i, ?_⟩
        unfold exitEpochAt
        cases read : s.validators.data[i]? with
        | none => simp
        | some v =>
          obtain ⟨w, found, kept⟩ := ok.registryLifecycle.validators i v read
          simpa [found] using kept.exitEpoch
      · simp [slashedAt, slashedFlagAt, exitEpochAt, ok.validators_eq
          ⟨h, ne_of_mem_of_not_mem m (by decide), ne_of_mem_of_not_mem m (by decide)⟩]

/-- A penalty paid from `z` means a slashed validator with an exit within 3,840 epochs of `z`.

If the vector is zero after epoch `E`, then `z` is also before `E + 8192`. -/
private theorem penalty_due_bounds
    -- A run from genesis reaches `z`.
    (gen : Genesis Config.mainnet checks o) (r : Run Config.mainnet checks o z)
    -- The paying state is at Electra or later.
    (e : .pectra ≤ z.1)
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
  have ⟨p1, p2, p3⟩ := epochTrace_preSlashingsInv b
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

/-- A slashing fold keeps old flags and only writes the vector when it sets a new flag. -/
private def SlashingFold (s t : BeaconState .mainnet f) : Prop :=
  (∀ i, slashedAt s i = true → slashedAt t i = true) ∧ SlashingsOrNewSlashed s t

private theorem SlashingFold.refl (s : BeaconState .mainnet f) : SlashingFold s s :=
  ⟨fun _ => id, .inl rfl⟩

private theorem SlashingFold.trans (a : SlashingFold s t) (b : SlashingFold t u) :
    SlashingFold s u := by
  refine ⟨fun i => b.1 i ∘ a.1 i, ?_⟩
  rcases a.2 with eq | ⟨i, clean, marked⟩
  · rcases b.2 with eq' | ⟨i, clean, marked⟩
    · exact .inl (eq'.trans eq)
    · exact .inr ⟨i, by grind [a.1 i], marked⟩
  · exact .inr ⟨i, clean, b.1 i marked⟩

private theorem slashedAt_of_frame (frame : Frame s t) (i : ℕ) :
    slashedAt s i = true → slashedAt t i = true := by
  have h := (SlashedPersistence.of_frame frame).slashedFlagAt_true (position := i)
  unfold slashedAt
  cases read : slashedFlagAt s i <;> simp_all

private theorem SlashingFold.slash (found : getValidator s j = .ok v)
    (eligible : isSlashableValidator v (getCurrentEpoch s) = true)
    (ok : slashValidator .mainnet s j = .ok t) : SlashingFold s t := by
  have clean : v.slashed = false := by simp_all [isSlashableValidator]
  have marked := (slashValidator_slashedFlag ok).1
  refine ⟨slashedAt_of_frame (frame_slashValidator ok).toFrame, .inr ⟨j.toNat, ?_, ?_⟩⟩
  · simp [slashedAt, slashedFlagAt, getValidator_eq_ok_iff.mp found, clean]
  · unfold slashedFlag getValidator at marked
    unfold slashedAt slashedFlagAt
    cases read : t.validators.data[j.toNat]? <;> simp_all [Except.map]

private theorem processBlock_slashings_of_quiet
    {engine : ExecutionEngine .mainnet f} {block : BeaconBlock .mainnet f}
    (ok : processBlock .mainnet checks engine s block = .ok t)
    (quiet : ∀ i, slashedAt t i = true → slashedAt s i = true) :
    t.slashings = s.slashings := by
  -- Parent requests precede both folds and preserve the vector and any flags already set.
  obtain ⟨input, proposed, done, first, _, p, a, last⟩ := processBlock_slashings ok
  have props : SlashingFold input proposed := by
    refine foldlM_ok_rel SlashingFold .refl .trans (fun _ _ _ h => ?_) p
    obtain ⟨r, _⟩ := processProposerSlashing_steps h
    exact .slash r.proposerOk r.slashable (slashValidator_of_processProposerSlashing h)
  have atts : SlashingFold proposed done :=
    foldlM_ok_rel SlashingFold .refl .trans (fun _ _ _ h =>
      foldlM_slashIfSlashable_rel SlashingFold .refl .trans (fun o n h => .slash o n h)
        (foldlM_slashIfSlashable_of_processAttesterSlashing h)) a
  rcases (props.trans atts).2 with same | ⟨i, clean, marked⟩
  · exact last.1.trans (same.trans first.1)
  · have := slashedAt_of_frame first.2.2 i (quiet i (slashedAt_of_frame last.2.2 i marked))
    grind

private theorem step_zero_of_gloas (st : Step .mainnet checks x y) (gloas : .glamsterdam ≤ x.1)
    (quiet : ∀ i, slashedAt y.2 i = true → slashedAt x.2 i = true) (z : SlashingsZeroAfter E x.2) :
    SlashingsZeroAfter E y.2 := by
  cases st with
  | slot ok =>
    obtain ⟨advanced, h, up⟩ := bind_ok_iff.mp ok
    -- Gloas is the last fork, so there is no upgrade after the reset.
    have le : y.fork ≤ x.fork := Nat.le_trans (Fork.le_last _) gloas
    obtain rfl := processUpgrades_eq_of_fork_le up le
    obtain ⟨r, rfl⟩ := advanceSlot_steps h
    exact advanceSlot_zero (Nat.le_trans (by decide) gloas) r z
  | block _ _ _ ok =>
    obtain ⟨r, rfl⟩ := applySignedBlock_steps ok
    intro k l h
    rw [processBlock_slashings_of_quiet r.processedOk quiet]
    exact z k l (Nat.le_trans h (congrArg (fun s => (computeEpochAtSlot .mainnet s).toNat)
      (frame_processBlock r.processedOk).slot).le)

private theorem run_slashingsZeroAfter (r : Run Config.mainnet checks m y)
    (e : .pectra ≤ m.1) (forks : y.1 < .glamsterdam ∨ .glamsterdam ≤ m.1)
    (q : ∀ i, slashedAt y.2 i = true → slashedAt m.2 i = true) :
    SlashingsZeroAfter (currentEpochNat m.2) y.2 := by
  induction r with
  | nil => exact fun k a b => absurd a (by omega)
  | @snoc a b r st ih =>
    have k i := run_persistence i (Run.nil.snoc st)
    have quiet i h := (run_persistence i r).2.2.1 (q i h)
    have prev := ih (forks.imp_left (Nat.lt_of_le_of_lt (k 0).1))
      (fun i h => q i ((k i).2.2.1 h))
    rcases forks with early | late
    · exact (step_potential_and_zero st ⟨Nat.le_trans e (run_fork_le r), early⟩).2 quiet prev
    · exact step_zero_of_gloas st (Nat.le_trans late (run_fork_le r)) quiet prev

end Helpers

/-- A payment in the window or its quiet suffix puts the exit within 12,031 epochs. -/
private theorem penalty_exit_le {checks : SignatureChecks}
    -- The states at genesis, the window boundaries, the suffix end and the payment.
    {genesisState windowStart windowEnd finalState z : ForkedBeaconState .mainnet}
    -- The first state satisfies mainnet genesis.
    (genesis : Genesis .mainnet checks genesisState)
    -- The prefix reaches the window.
    (before : Run .mainnet checks genesisState windowStart)
    -- The window may contain slashings.
    (attack : Run .mainnet checks windowStart windowEnd)
    -- The suffix follows the window.
    (after : Run .mainnet checks windowEnd finalState)
    -- The window begins at Electra or later.
    (electra : .pectra ≤ windowStart.fork)
    -- The suffix stays before Gloas or starts in Gloas.
    (forks : finalState.fork < .glamsterdam ∨ .glamsterdam ≤ windowEnd.fork)
    -- The suffix sets no new flag.
    (quiet : ∀ i, slashedFlagAt finalState.state i = some true →
      slashedFlagAt windowEnd.state i = some true)
    -- The paying state lies in the window or in its suffix.
    (onRun : (∃ (a : Run .mainnet checks windowStart z) (b : Run .mainnet checks z windowEnd),
        attack = a.append b) ∨
      ∃ (a : Run .mainnet checks windowEnd z) (b : Run .mainnet checks z finalState),
        after = a.append b)
    -- The slashings stage after the slot cache and earlier epoch stages changes this balance.
    {i : ℕ} (paid : ∃ c s t, processSlot z.2 = .ok c ∧
      EpochTrace (action Config.mainnet checks) (stagesBefore .slashings) c s ∧
      processSlashings s = .ok t ∧ t.balances.data[i]? ≠ s.balances.data[i]?) :
    -- The exit recorded at the end of the window falls within the horizon.
    ∃ v, windowEnd.state.validators.data[i]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      v.exitEpoch.toNat ≤ (getCurrentEpoch windowEnd.state).toNat + 12031 := by
  have hSlashedIff {y : ForkedBeaconState .mainnet} {i} :
      slashedFlagAt y.2 i = some true ↔ slashedAt y.2 i = true := by
    unfold slashedAt slashedFlagAt
    cases y.2.validators.data[i]? <;> simp
  have hElectraEnd := Nat.le_trans electra (run_fork_le attack)
  suffices h : exitEpochAt windowEnd.2 i ≠ FAR_FUTURE_EPOCH ∧
      (exitEpochAt windowEnd.2 i).toNat ≤ currentEpochNat windowEnd.2 + 12031 by
    unfold exitEpochAt at h
    cases found : windowEnd.2.validators.data[i]? <;> simp_all [currentEpochNat]
  rcases onRun with ⟨a, b, _⟩ | ⟨a, b, _⟩
  -- Paid inside the window: the exit comes within 3,840 epochs of payment.
  · have k := run_persistence i b
    have d := penalty_due_bounds (E := 0) genesis (before.append a)
      (Nat.le_trans electra (run_fork_le a)) paid
    rw [k.2.2.2 d.2.1]
    exact ⟨d.2.1, by have := k.2.1; omega⟩
  -- Paid after the window: the vector forgets the window 8,192 epochs after its end.
  --
  -- 3,840 is half of `EPOCHS_PER_SLASHINGS_VECTOR` less `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.
  · have pz := forks.imp_left (Nat.lt_of_le_of_lt (run_fork_le b))
    have k := run_persistence i a
    have d := penalty_due_bounds (E := currentEpochNat windowEnd.2) genesis
      ((before.append attack).append a) (Nat.le_trans hElectraEnd k.1) paid
    have := d.2.2.2 (run_slashingsZeroAfter a hElectraEnd pz fun i h =>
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
  exact penalty_exit_le genesis before attack after electra (.inl beforeGloas) quiet onRun
    ⟨cached, beforeSlashings, afterSlashings, slotOk, stages, slashingsOk, pays⟩

/-! ## Payments on mainnet Gloas runs -/

/-- An epoch transition in the run changes this validator's balance at the slashings stage. -/
@[expose] def PaysCorrelationPenalty {checks : SignatureChecks}
    {x y : ForkedBeaconState .mainnet} (run : Run .mainnet checks x y) (i : ℕ) : Prop :=
  ∃ (z w : ForkedBeaconState .mainnet) (ok : advanceSlotAcross .mainnet checks z = .ok w),
    run.Contains (.slot ok) ∧
    -- Only the last slot executes the epoch stages.
    (z.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 ∧
    ∃ cached s t, processSlot z.state = .ok cached ∧
      EpochTrace (action .mainnet checks) (stagesBefore .slashings) cached s ∧
      processSlashings s = .ok t ∧ t.balances.data[i]? ≠ s.balances.data[i]?

/-- A payer exits by 12,031 epochs after a Gloas window followed by no new slashings. -/
theorem correlationPenalty_exitEpoch_le_of_gloas {checks : SignatureChecks}
    -- The states at genesis, the ends of the window and the end of the suffix.
    {g x y z : ForkedBeaconState .mainnet}
    -- The run starts at mainnet genesis.
    (genesis : Genesis .mainnet checks g)
    -- The prefix reaches the window.
    (before : Run .mainnet checks g x)
    -- The window starts in Gloas.
    (window : Run .mainnet checks x y) (gloas : .glamsterdam ≤ x.fork)
    -- A run follows the window.
    (suffix : Run .mainnet checks y z)
    -- No new slashed flag appears on the suffix.
    (quiet : ∀ j, slashedFlagAt z.state j = some true → slashedFlagAt y.state j = some true)
    -- The validator pays during the window or the suffix.
    {i : ℕ} (pays : PaysCorrelationPenalty (window.append suffix) i) :
    -- The exit recorded at the end of the window falls within the horizon.
    ∃ v, y.state.validators.data[i]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      v.exitEpoch.toNat ≤ (getCurrentEpoch y.state).toNat + 12031 := by
  obtain ⟨u, w, ok, member, _, paid⟩ := pays
  refine penalty_exit_le genesis before window suffix (Nat.le_trans (by decide) gloas)
    (.inr (Nat.le_trans gloas (run_fork_le window))) quiet ?_ paid
  rcases (window.contains_append suffix _).mp member with h | h
  · obtain ⟨pre, post, split⟩ := window.contains_split _ h
    exact .inl ⟨pre, _, split.trans (Run.snoc_append_eq ..)⟩
  · obtain ⟨pre, post, split⟩ := suffix.contains_split _ h
    exact .inr ⟨pre, _, split.trans (Run.snoc_append_eq ..)⟩

/-! ## Gloas departure charges

[EIP-7732] puts parent requests before slashings, so either queue of [EIP-8061] can pay for an exit.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
[EIP-8061]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md#churn-computations
-/

open Apriori

/-- The first slashing block starts with this effective balance and no assigned exit. -/
@[expose] def FirstSlashingWithoutExit {checks : SignatureChecks}
    {x y : ForkedBeaconState .mainnet} (window : Run .mainnet checks x y) (i weight : ℕ) : Prop :=
  ∃ a b, ∃ (st : Step .mainnet checks a b) (v : Validator),
    window.Contains st ∧ a.state.validators.data[i]? = some v ∧ v.slashed = false ∧
    v.exitEpoch = FAR_FUTURE_EPOCH ∧ weight = v.effectiveBalance.toNat ∧
    slashedFlagAt b.state i = some true

/-- Capacity in Gwei through an inclusive exit horizon at an active balance ceiling in Gwei. -/
@[expose] def gloasDepartureBudget (x : ForkedBeaconState .mainnet) (gloas : .glamsterdam ≤ x.fork)
    (ceiling horizon : ℕ) : ℕ :=
  let electra : .pectra ≤ x.fork := Nat.le_trans (by decide) gloas
  let now := (getCurrentEpoch x.state).toNat
  let exit := (x.state.earliestExitEpoch electra).toNat
  let consolidation := (x.state.earliestConsolidationEpoch electra).toNat
  -- Each queue contributes its unspent carry only if its epoch falls within the horizon.
  (if exit ≤ horizon then (x.state.exitBalanceToConsume electra).toNat else 0) +
    (if consolidation ≤ horizon then (x.state.consolidationBalanceToConsume electra).toNat else 0) +
    -- Count each rate from the later of the current epoch and that queue's epoch.
    (horizon + 1 - max now exit) * gloasExitChurn .mainnet .mainnet ceiling +
    (horizon + 1 - max now consolidation) * gloasConsolidationChurn .mainnet .mainnet ceiling

section Gloas

variable {checks : SignatureChecks} {g x y z : ForkedBeaconState .mainnet}
  {window : Run .mainnet checks x y} {i weight : ℕ}

/-- The first slashing gives a charge at the recorded exit, even if a parent request set it. -/
private theorem FirstSlashingWithoutExit.charge (h : FirstSlashingWithoutExit window i weight) :
    { index := i, epoch := (exitEpochAt y.state i).toNat, amount := weight } ∈
      window.departureCharges := by
  obtain ⟨a, b, step, v, member, found, clean, unset, rfl, marked⟩ := h
  obtain ⟨pre, post, rfl⟩ := window.contains_split step member
  have assigned := step_slashed_assigns_exit (i := i) step
    (by simp [slashedAt, slashedFlagAt, found, clean]) (by simp [slashedAt, marked])
  -- An assigned exit cannot change between the slashing block and the end of the window.
  rw [(run_persistence i post).2.2.2 assigned, Run.departureCharges_append, Run.departureCharges]
  apply List.mem_append_left
  apply List.mem_append_right
  obtain ⟨w, read, _⟩ := Option.map_eq_some_iff.mp marked
  simp only [exitEpochAt, read, Option.map_some, Option.getD_some] at assigned ⊢
  exact step.mem_departureCharges found read unset assigned

open Classical in
/-- The Gloas queues bound the stake at first slashing that exits by the chosen epoch. -/
theorem newlySlashedStake_exitBy_le_of_gloas
    -- A mainnet genesis state.
    (genesis : Genesis .mainnet checks g)
    -- The prefix reaches the start of the window.
    (before : Run .mainnet checks g x)
    -- The slashing window starts in Gloas.
    (window : Run .mainnet checks x y) (gloas : .glamsterdam ≤ x.fork)
    -- Each total active balance read at the start of a step is at most this many Gwei.
    (ceiling : ℕ) (active : ∀ {a b} (step : Step .mainnet checks a b), window.Contains step →
      ∀ total, getTotalActiveBalance a.state = .ok total → total.toNat ≤ ceiling)
    -- The validators and their effective balances in Gwei.
    (members : Finset ℕ) (weight : ℕ → ℕ)
    -- Each member has this balance and no exit at entry to its first slashing block.
    (fresh : ∀ i ∈ members, FirstSlashingWithoutExit window i (weight i))
    -- The last exit epoch to count.
    (horizon : ℕ) :
    -- The sum counts each validator once, at its effective balance before the block.
    ∑ i ∈ members with ∃ v, y.state.validators.data[i]? = some v ∧ v.exitEpoch.toNat ≤ horizon,
        weight i ≤ gloasDepartureBudget x gloas ceiling horizon := by
  let charges := window.departureCharges.filter fun c => c.epoch ≤ horizon
  -- Reachability supplies 64-bit registry positions even in Gloas.
  have indexable {a b} (step : Step .mainnet checks a b) (h : window.Contains step) :=
    window.steps_indexable ((before.append window).invariant genesis.invariant).registryIndexable
      step h
  refine Nat.le_trans (m := (charges.map (·.amount)).sum) ?_ ?_
  · -- Distinct indices pick distinct charges, including exits assigned by parent requests.
    let charge (i : ℕ) : DepartureCharge :=
      { index := i, epoch := (exitEpochAt y.state i).toNat, amount := weight i }
    have unique : charges.Nodup := (departureCharges_run_indices window).of_map.filter _
    rw [← List.sum_toFinset _ unique]
    refine Finset.sum_le_sum_of_injOn charge ?_ ?_ (fun _ _ => Nat.le_refl _) (fun _ _ _ =>
      Nat.zero_le _)
    · exact fun _ _ _ _ eq => congrArg DepartureCharge.index eq
    · intro c image
      obtain ⟨i, m, rfl⟩ := Finset.mem_image.mp image
      obtain ⟨inside, v, read, le⟩ := Finset.mem_filter.mp m
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(fresh i inside).charge,
        by simpa [charge, exitEpochAt, read] using le⟩)
  · cases horizon with
    | zero =>
      -- Every assignment lies at least one epoch beyond the start.
      have empty : charges = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro c member
        obtain ⟨mem, h⟩ := List.mem_filter.mp member
        have := Run.departureCharges_epoch_ge_start_of_indexable window indexable c mem
        simp at h
        omega
      rw [empty]
      exact Nat.zero_le _
    | succ high =>
      refine departure_charges_le_window_electra_cap window (Nat.le_trans (by decide) gloas)
        high (gloasConsolidationChurn .mainnet .mainnet ceiling)
        (gloasExitChurn .mainnet .mainnet ceiling) indexable ?_ ?_
      · intro a b step member rate computed
        have late : .glamsterdam ≤ a.fork :=
          Nat.le_trans gloas (window.fork_le_of_contains member)
        have exit := computed
        simp only [exitChurnLimitAtFork, late, ↓reduceIte] at exit
        obtain ⟨t, read, _⟩ := getExitChurnLimit_ok_iff.mp exit
        exact (exitChurnLimitAtFork_le_gloasExitChurn late read computed).trans
          (gloasExitChurn_mono (active step member t read))
      · -- A consolidation inside a block reads the same rate as at block entry.
        intro site member _ rate computed
        obtain ⟨a, b, step, inside, _, same⟩ := consolidationSite_rate_any_fork window site member
        have late : .glamsterdam ≤ a.fork :=
          Nat.le_trans gloas (window.fork_le_of_contains inside)
        have rateOk := same rate computed
        obtain ⟨t, read, _⟩ := (getConsolidationChurnLimit_ok_iff_of_gloas late).mp rateOk
        rw [consolidationChurnLimit_eq_gloasConsolidationChurn late read rateOk]
        exact gloasConsolidationChurn_mono (active step inside t read)

open Classical in
/-- The two queues bound newly slashed stake that pays in a Gloas window or its quiet suffix. -/
theorem newlySlashedStake_paying_le_of_gloas
    -- A mainnet genesis state.
    (genesis : Genesis .mainnet checks g)
    -- The prefix reaches the start of the window.
    (before : Run .mainnet checks g x)
    -- The slashing window starts in Gloas.
    (window : Run .mainnet checks x y) (gloas : .glamsterdam ≤ x.fork)
    -- Each total active balance read at the start of a window step is at most this many Gwei.
    (ceiling : ℕ) (active : ∀ {a b} (step : Step .mainnet checks a b), window.Contains step →
      ∀ total, getTotalActiveBalance a.state = .ok total → total.toNat ≤ ceiling)
    -- The validators and their effective balances in Gwei.
    (members : Finset ℕ) (weight : ℕ → ℕ)
    -- Each member has this balance and no exit at entry to its first slashing block.
    (fresh : ∀ i ∈ members, FirstSlashingWithoutExit window i (weight i))
    -- A run follows the window.
    (suffix : Run .mainnet checks y z)
    -- No new slashed flag appears on the suffix.
    (quiet : ∀ j, slashedFlagAt z.state j = some true → slashedFlagAt y.state j = some true) :
    -- Count only validators whose balance changes at a slashings stage of the combined run.
    ∑ i ∈ members with PaysCorrelationPenalty (window.append suffix) i, weight i ≤
      gloasDepartureBudget x gloas ceiling ((getCurrentEpoch y.state).toNat + 12031) := by
  refine Nat.le_trans ?_ (newlySlashedStake_exitBy_le_of_gloas genesis before window gloas
    ceiling active members weight fresh _)
  apply Finset.sum_le_sum_of_subset
  intro i member
  obtain ⟨inside, pays⟩ := Finset.mem_filter.mp member
  obtain ⟨v, found, _, le⟩ :=
    correlationPenalty_exitEpoch_le_of_gloas genesis before window gloas suffix quiet pays
  exact Finset.mem_filter.mpr ⟨inside, v, found, le⟩

end Gloas

end

end EthLib.Consensus.DirectSafety
