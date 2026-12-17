module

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
theorem Run.compounding_of_exit_assigned
    -- A run from `x` to `y`.
    {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A position `i` of the registry and a validator `v`.
    (i : Nat) (v : Validator)
    -- The registry of `x` holds `v` at `i`.
    (found : x.state.validators.data[i]? = some v)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The registry of `y` holds some `w` at `i`.
    ∃ w, y.state.validators.data[i]? = some w ∧
      -- If `w` has compounding credentials, then `v` had them.
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
  have kept := (CapStep.run run caps).1
  obtain ⟨w, read, _⟩ := kept.monotone i v found
  exact ⟨w, read, (kept.frozen i v w found read assigned).2⟩

/-- Each validator reached from genesis has an effective balance at most its cap.

The preset caps are assumed in order.

`MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.

`MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
-/
theorem Run.effectiveBalance_capped {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) :
    ∀ v ∈ x.state.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset x.fork v :=
  (CapStep.run run caps).1.capped genesis.effectiveBalance_capped

/-- An existing validator's cap cannot decrease along a run. -/
theorem Run.validatorCap_mono
    -- A run from `x` to `y`.
    {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A position `i` of the registry and a validator `v`.
    (i : Nat) (v : Validator)
    -- The registry of `x` holds `v` at `i`.
    (found : x.state.validators.data[i]? = some v) :
    -- The registry of `y` holds some `w` at `i`.
    ∃ w, y.state.validators.data[i]? = some w ∧
      -- The cap of `v` at the fork of `x` is at most the cap of `w` at the fork of `y`.
      maxEffectiveBalanceAtFork preset x.fork v ≤
        maxEffectiveBalanceAtFork preset y.fork w :=
  (CapStep.run run caps).1.monotone i v found

/-- The fork upgrades of a slot lower no cap of an existing validator. -/
theorem processUpgrades_validatorCap_mono
    -- The states before and after the upgrades.
    {s t : ForkedBeaconState preset}
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The upgrades due take `s` to `t`.
    (ok : processUpgrades config checks s = .ok t)
    -- A position `i` of the registry and a validator `u`.
    (i : Nat) (u : Validator)
    -- The registry of `s` holds `u` at `i`.
    (found : s.state.validators.data[i]? = some u) :
    -- The registry of `t` holds some `w` at `i`.
    ∃ w, t.state.validators.data[i]? = some w ∧
      -- The cap of `u` at the fork of `s` is at most the cap of `w` at the fork of `t`.
      maxEffectiveBalanceAtFork preset s.fork u ≤
        maxEffectiveBalanceAtFork preset t.fork w :=
  processUpgrades_induction (property := fun r => ∃ w, r.state.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset s.fork u ≤
        maxEffectiveBalanceAtFork preset r.fork w)
    (fun held stepOk => by
      obtain ⟨w, read, le⟩ := held
      obtain ⟨z, read', le'⟩ := (CapStep.upgrade caps stepOk).1.monotone i w read
      exact ⟨z, read', UInt64.le_trans le le'⟩)
    ⟨u, found, UInt64.le_refl _⟩ ok

/-- The cap at an existing index cannot decrease during an epoch. -/
theorem processEpoch_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStep.epoch ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a proposer slashing. -/
theorem processProposerSlashing_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing}
    (ok : processProposerSlashing config checks s slashing = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStep.proposerSlashing ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in an attester slashing. -/
theorem processAttesterSlashing_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStep.attesterSlashing ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a deposit. -/
theorem processDeposit_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStep.processDeposit ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a voluntary exit. -/
theorem processVoluntaryExit_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks s signed = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStep.exit (processVoluntaryExit_initiates ok)).1.monotone i v found

/-- The cap at an existing index cannot decrease in a change of BLS credentials. -/
theorem processBlsToExecutionChange_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStep.blsChange ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a withdrawal request. -/
theorem processWithdrawalRequest_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStep.withdrawalRequest ok).1.monotone i v found

/-- The cap at an existing index cannot decrease in a consolidation request.

This needs `MIN_ACTIVATION_BALANCE` to be at most `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem processConsolidationRequest_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processConsolidationRequest config s electra request = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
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
    EffectiveBalancesCapped t.val.state :=
  (CapStep.upgrade caps ok).1.capped capped

/-- The epoch prefix before payments preserves effective-balance caps. -/
theorem capped_epochBeforePayments
    {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork v) :
    ∀ v ∈ t.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork v := by
  rw [epochBeforePayments_eq_run] at ok
  exact (CapStep.epochTrace (EpochTrace.run_ok_iff.mp ok)).capped capped

/-- The cap at an existing index cannot decrease during a block. -/
theorem processBlock_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : processBlock config checks engine s block = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStep.block order ok).1.monotone i v found

end EthLib.Consensus
