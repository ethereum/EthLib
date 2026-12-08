module

public import EthLib.Consensus.Proofs.Transition.ExitStep
public import EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# Validator effective-balance caps

Each validator's effective balance is at most the cap of its withdrawal credentials.

Genesis gives it, and every step keeps it.

An epoch and a slot keep it at every fork.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A validator with an assigned exit never gains compounding credentials along a run. -/
theorem Run.compounding_of_exit_assigned {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (i : Nat) (v : Validator)
    (found : x.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
  have kept := run.exitStep caps
  -- The registry only grows, so the position still holds a validator.
  have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 kept.size
  have read := Array.getElem?_eq_getElem inside
  exact ⟨_, read, (kept.exits i v _ found read assigned).2.2⟩

/-- The cap at an existing index cannot decrease during an epoch. -/
theorem processEpoch_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.epoch ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a proposer slashing. -/
theorem processProposerSlashing_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks s slashing = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.proposerSlashing ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in an attester slashing. -/
theorem processAttesterSlashing_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.attesterSlashing ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a deposit. -/
theorem processDeposit_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.processDeposit ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a voluntary exit. -/
theorem processVoluntaryExit_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks s signed = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.exit (processVoluntaryExit_initiates ok)).1.monotone i v found

/-- The cap at an existing index cannot decrease in a change of BLS credentials. -/
theorem processBlsToExecutionChange_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.blsChange ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a withdrawal request. -/
theorem processWithdrawalRequest_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.withdrawalRequest ok).1.monotone i v found

/-- From PQ, the cap at an existing index cannot decrease in a voluntary exit request. -/
theorem processVoluntaryExitRequest_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {pq : .pq ≤ f} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · exact ⟨v, found, UInt64.le_refl _⟩
  · exact (CapStep.exit exited).1.monotone i v found

/-- The cap at an existing index cannot decrease in a consolidation request.

This needs `MIN_ACTIVATION_BALANCE` to be at most `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem processConsolidationRequest_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processConsolidationRequest config s electra request = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.consolidationRequest compounding ok).1.monotone i v found

/-- One epoch keeps each effective balance at most the largest one of its validator. -/
theorem processEpoch_capped {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) (capped : EffectiveBalancesCapped s) :
    EffectiveBalancesCapped t :=
  (CapStep.epoch ok).1.capped capped

/-- One slot keeps each effective balance at most the largest one of its validator. -/
theorem advanceSlot_capped {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) (capped : EffectiveBalancesCapped s) :
    EffectiveBalancesCapped t :=
  (CapStep.slot ok).1.capped capped

/-- A block keeps each effective balance at most the largest one of its validator, at every fork.

The activation balance must be at most the cap of compounding credentials.

Then a switch to compounding credentials never lowers a cap. -/
theorem processBlock_capped {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processBlock config checks engine s block = .ok t) (capped : EffectiveBalancesCapped s) :
    EffectiveBalancesCapped t :=
  (CapStep.block compounding ok).1.capped capped

/-- The upgrade to the next fork keeps each effective balance at most the cap of its validator.

The caps of the preset are assumed in order.

The largest balance before Electra must be at most the least one from Electra.

That one must be at most the largest one for compounding credentials. -/
theorem upgradeNext_capped {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (ok : upgradeNext config checks s = .ok t) (capped : EffectiveBalancesCapped s.state) :
    EffectiveBalancesCapped t.val.state := by
  by_cases beforePq : t.val.fork < .pq
  · exact (CapStep.upgrade caps ok beforePq).1.capped capped
  -- Only the upgrade from Heze reaches PQ, and it keeps balances and credentials.
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case hegota =>
    obtain ⟨after, upgraded, rfl⟩ := ok
    intro w member
    obtain ⟨position, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    have size := upgradeToPq_validators_size upgraded
    obtain ⟨migrated, found, holds⟩ :=
      upgradeToPq_validator upgraded (Array.getElem?_eq_getElem (size ▸ inside))
    obtain rfl := Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans found)
    obtain ⟨-, balance, credentials⟩ := holds.kept
    have old := capped _ (Array.getElem_mem (size ▸ inside))
    simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance,
      hasCompoundingWithdrawalCredential] at old
    simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance,
      hasCompoundingWithdrawalCredential, balance, credentials]
    exact old
  all_goals (obtain ⟨_, _, rfl⟩ := ok; exact absurd (by dsimp only; decide) beforePq)

/-- An upgrade keeps each validator, and does not lower its cap. -/
theorem upgradeNext_validatorCap_mono {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset) (ok : upgradeNext config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.state.validators.data[i]? = some v) :
    ∃ w, t.val.state.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset s.fork v ≤
        withdrawalMaxEffectiveBalance preset t.val.fork w := by
  by_cases beforePq : t.val.fork < .pq
  · exact (CapStep.upgrade caps ok beforePq).1.monotone i v found
  -- Only the upgrade from Heze reaches PQ, and it keeps the credentials.
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case hegota =>
    obtain ⟨after, upgraded, rfl⟩ := ok
    obtain ⟨migrated, read, holds⟩ := upgradeToPq_validator upgraded found
    obtain ⟨-, -, credentials⟩ := holds.kept
    refine ⟨migrated, read, ?_⟩
    simp +decide only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance,
      hasCompoundingWithdrawalCredential, credentials]
    exact UInt64.le_refl _
  all_goals (obtain ⟨_, _, rfl⟩ := ok; exact absurd (by dsimp only; decide) beforePq)

/-- The fork upgrades of a slot lower no cap of an existing validator. -/
theorem processUpgrades_validatorCap_mono {s t : ForkedBeaconState preset}
    (caps : CapOrder preset)
    (ok : processUpgrades config checks s = .ok t)
    (i : Nat) (u : Validator)
    (found : s.state.validators.data[i]? = some u) :
    ∃ w, t.state.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset s.fork u ≤
        withdrawalMaxEffectiveBalance preset t.fork w :=
  processUpgrades_induction (property := fun r => ∃ w, r.state.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset s.fork u ≤
        withdrawalMaxEffectiveBalance preset r.fork w)
    (fun held stepOk => by
      obtain ⟨w, read, le⟩ := held
      obtain ⟨z, read', le'⟩ := upgradeNext_validatorCap_mono caps stepOk i w read
      exact ⟨z, read', UInt64.le_trans le le'⟩)
    ⟨u, found, UInt64.le_refl _⟩ ok

/-- An existing validator's cap cannot decrease along a run. -/
theorem Run.validatorCap_mono {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (i : Nat) (v : Validator)
    (found : x.state.validators.data[i]? = some v) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset x.fork v ≤
        withdrawalMaxEffectiveBalance preset y.fork w := by
  induction run with
  | nil => exact ⟨v, found, UInt64.le_refl _⟩
  | @snoc middle last pre step ih =>
    obtain ⟨u, read, first⟩ := ih
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨w, read', second⟩ :=
        (CapStep.processBlock caps blockRun.processedOk).monotone i u read
      exact ⟨w, read', UInt64.le_trans first second⟩
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      obtain ⟨m, readM, second⟩ := (CapStep.advanceSlot slotOk).monotone i u read
      obtain ⟨w, read', third⟩ := processUpgrades_induction (forked := ⟨middle.fork, advanced⟩)
        (property := fun z => ∃ w, z.state.validators.data[i]? = some w ∧
          withdrawalMaxEffectiveBalance preset middle.fork m ≤
            withdrawalMaxEffectiveBalance preset z.fork w)
        (fun ⟨w, readW, le⟩ computed =>
          let ⟨z, readZ, le'⟩ := upgradeNext_validatorCap_mono caps computed i w readW
          ⟨z, readZ, UInt64.le_trans le le'⟩)
        ⟨m, readM, UInt64.le_refl _⟩ upgrades
      exact ⟨w, read', UInt64.le_trans (UInt64.le_trans first second) third⟩

/-- Each validator reached from genesis has an effective balance at most its cap.

The preset caps are assumed in order.

`MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.

`MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
-/
theorem Run.effectiveBalance_capped {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) :
    ∀ v ∈ x.state.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset x.fork v := by
  induction run with
  | nil => exact genesis.effectiveBalance_capped
  | snoc pre step ih =>
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_capped caps.compounding blockRun.processedOk ih
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      exact processUpgrades_induction (forked := ⟨_, advanced⟩)
        (property := fun u => EffectiveBalancesCapped u.state)
        (fun held computed => upgradeNext_capped caps computed held)
        (advanceSlot_capped slotOk ih) upgrades

/-- The epoch prefix before payments preserves effective-balance caps. -/
theorem capped_epochBeforePayments
    {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork v) :
    ∀ v ∈ t.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork v := by
  rw [epochBeforePayments_eq_run] at ok
  exact (CapStep.epochTrace (EpochTrace.run_ok_iff.mp ok)).capped capped

/-- The cap at an existing index cannot decrease during a block. -/
theorem processBlock_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processBlock config checks engine s block = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStep.block order ok).1.monotone i v found

end EthLib.Consensus
