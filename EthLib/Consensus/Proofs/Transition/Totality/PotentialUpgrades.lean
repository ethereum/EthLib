module

public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.Shape
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: an upgrade raises the supply potential only by the excess of slashed balances

Most upgrades carry the registry, the balances and the slashings as they are.

The upgrade to Electra moves the balance of each validator not yet active to a pending deposit.

It also queues the excess of each compounding balance above the least balance to activate.

Before Electra each effective balance is at most that least balance, so no share grows.

A slashed validator has no share, so what the upgrade queues for it is new to the potential, once.

The upgrade to Gloas can only remove pending deposits, when it funds builders from them.

The upgrade to PQ only lowers exit and withdrawable epochs, so no share grows.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The balance that the upgrade to Electra would queue for one validator, if it is slashed.

That is its whole balance if it was never activated.

Otherwise it is the excess above the least balance to activate, with compounding credentials.

A slashed validator has no share to give that balance up from. -/
def slashedQueued (preset : Preset) (validator : Validator) (balance : Nat) : Nat :=
  if validator.slashed then
    if validator.activationEpoch = FAR_FUTURE_EPOCH then balance
    else if hasCompoundingWithdrawalCredential validator then
      balance - preset.MIN_ACTIVATION_BALANCE.toNat
    else 0
  else 0

/-- The balance that the upgrade to Electra would queue for the slashed validators.

It counts the whole balance of a slashed validator never activated.

It counts the compounding excess of the other slashed validators. -/
def slashedExcess {fork : Fork} (state : BeaconState preset fork) : Nat :=
  ((List.range state.validators.data.size).map fun j =>
    ((state.validators.data[j]?).map fun validator =>
      slashedQueued preset validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0)).getD
        0).sum

/-- What one validator adds to the potential and to the balance that Electra would queue for it. -/
private def upgradeTerm (preset : Preset) (validator : Validator) (balance epoch : Nat) : Nat :=
  potentialShare validator balance epoch + slashedQueued preset validator balance

/-- The term of the validator at a position, and zero past the registry. -/
private def upgradeTermAt {fork : Fork} (state : BeaconState preset fork) (epoch j : Nat) : Nat :=
  ((state.validators.data[j]?).map fun validator =>
    upgradeTerm preset validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD 0

/-- The sum of the terms over the registry. -/
private def upgradeTerms {fork : Fork} (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).map (upgradeTermAt state epoch)).sum

/-- The potential plus the queued slashed balances splits into the queues and the terms. -/
private theorem supplyPotential_add_slashedExcess {fork : Fork} (state : BeaconState preset fork)
    (epoch : Nat) :
    supplyPotential state epoch + slashedExcess state =
      slashedBalanceSum state + pendingDepositSum state + upgradeTerms state epoch := by
  unfold supplyPotential slashedExcess upgradeTerms
  rw [Nat.add_assoc (slashedBalanceSum state + pendingDepositSum state), ← List.sum_map_add]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  unfold upgradeTermAt upgradeTerm
  cases state.validators.data[j]? <;> rfl

/-- The same registry, balances and slashings, with no more queued, give no more potential. -/
private theorem supplyPotential_le_of_kept {fork post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (validators : after.validators.data = state.validators.data)
    (balances : after.balances.data = state.balances.data)
    (slashings : after.slashings = state.slashings)
    (pending : pendingDepositSum after ≤ pendingDepositSum state) (epoch : Nat) :
    supplyPotential after epoch ≤ supplyPotential state epoch := by
  unfold supplyPotential
  rw [validators, balances, slashedBalanceSum_eq_of_slashings slashings]
  omega

/-- A state with the same registry and balances queues the same slashed balances. -/
private theorem slashedExcess_eq_of_kept {fork post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (validators : after.validators.data = state.validators.data)
    (balances : after.balances.data = state.balances.data) :
    slashedExcess after = slashedExcess state := by
  unfold slashedExcess
  rw [validators, balances]

/-- A sum over a range falls by an amount when one term does and the others stay. -/
private theorem sum_range_add_le {f g : Nat → Nat} {index amount : Nat} :
    ∀ {n : Nat}, index < n → (∀ j, j ≠ index → f j = g j) → f index + amount ≤ g index →
      ((List.range n).map f).sum + amount ≤ ((List.range n).map g).sum
  | 0, inside, _, _ => absurd inside (Nat.not_lt_zero _)
  | n + 1, inside, others, moved => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases last : index = n
    · subst last
      have same : ((List.range index).map f).sum = ((List.range index).map g).sum :=
        congrArg List.sum (List.map_congr_left fun j member =>
          others j (Nat.ne_of_lt (List.mem_range.mp member)))
      omega
    · have earlier := sum_range_add_le (n := n) (by omega) others moved
      have kept := others n (Ne.symm last)
      omega

/-- The terms fall by an amount when the term at one position does and the others stay. -/
private theorem upgradeTerms_add_le {fork : Fork} {state after : BeaconState preset fork}
    {index epoch amount : Nat} (size : after.validators.data.size = state.validators.data.size)
    (inside : index < state.validators.data.size)
    (others : ∀ j, j ≠ index → after.validators.data[j]? = state.validators.data[j]? ∧
      after.balances.data[j]? = state.balances.data[j]?)
    (moved : upgradeTermAt after epoch index + amount ≤ upgradeTermAt state epoch index) :
    upgradeTerms after epoch + amount ≤ upgradeTerms state epoch := by
  unfold upgradeTerms
  rw [size]
  refine sum_range_add_le inside (fun j other => ?_) moved
  unfold upgradeTermAt
  rw [(others j other).1, (others j other).2]

/-- Queueing a validator not yet active gives up at least its balance from its term. -/
private theorem upgradeTerm_preActivation (validator : Validator) (balance epoch : Nat)
    (waiting : validator.activationEpoch = FAR_FUTURE_EPOCH) :
    upgradeTerm preset
        { validator with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH }
        0 epoch + balance ≤
      upgradeTerm preset validator balance epoch := by
  unfold upgradeTerm potentialShare slashedQueued
  by_cases slashed : validator.slashed = true
  · simp [slashed, waiting]
  · simp only [slashed]
    split_ifs <;> simp

/-- Queueing the excess of a compounding balance gives up at least that excess from its term.

The effective balance must be at most the least balance to activate. -/
private theorem upgradeTerm_compounding (validator : Validator) (balance epoch : Nat)
    (compounding : hasCompoundingWithdrawalCredential validator = true)
    (capped : validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat)
    (above : preset.MIN_ACTIVATION_BALANCE.toNat < balance) :
    upgradeTerm preset validator preset.MIN_ACTIVATION_BALANCE.toNat epoch +
        (balance - preset.MIN_ACTIVATION_BALANCE.toNat) ≤
      upgradeTerm preset validator balance epoch := by
  unfold upgradeTerm potentialShare slashedQueued
  by_cases slashed : validator.slashed = true
  · simp only [slashed, compounding]
    split_ifs <;> omega
  · simp only [slashed]
    split_ifs <;> omega

/-- Queueing a validator not yet active never raises the potential plus the slashed queue. -/
private theorem queuePreActivation_step {state after : BeaconState preset .pectra}
    -- Queueing the balance of the validator at `index` takes `state` to `after`.
    {index : ValidatorIndex} (computed : queuePreActivation state (by decide) index = .ok after)
    -- An epoch at which the potential is read.
    (epoch : Nat)
    -- The validator at `index` has no activation epoch.
    (waiting : ∀ validator, state.validators.data[index.toNat]? = some validator →
      validator.activationEpoch = FAR_FUTURE_EPOCH) :
    -- The potential plus the slashed queue does not rise.
    supplyPotential after epoch + slashedExcess after ≤
        supplyPotential state epoch + slashedExcess state ∧
      -- Each activation epoch stays.
      (∀ j : Nat, (after.validators.data[j]?).map Validator.activationEpoch =
        (state.validators.data[j]?).map Validator.activationEpoch) ∧
      -- Each validator was there before, or has a zero effective balance.
      ∀ validator ∈ after.validators.data,
        validator ∈ state.validators.data ∨ validator.effectiveBalance = 0 := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, balance, gotBalance, pending, appended, _, set₁, _, set₂, shape⟩ :=
    computed
  obtain ⟨inside₁, rfl⟩ := setBalance_ok set₁
  obtain ⟨inside₂, rfl⟩ := setValidator_ok set₂
  have read := getValidator_eq_ok_iff.mp found
  have readBalance := getBalance_eq_ok_iff.mp gotBalance
  have inside : index.toNat < state.validators.data.size := inside₂
  -- The validator at the index has a zero effective balance, and its balance becomes zero.
  have validators : after.validators.data = state.validators.data.set index.toNat
      { validator with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH }
      inside := by
    rw [← shape]
    simp [BeaconState.putValidator, BeaconState.putBalance]
  have balances : after.balances.data = state.balances.data.set index.toNat 0 inside₁ := by
    rw [← shape]
    simp [BeaconState.putValidator, BeaconState.putBalance]
  have slashings : after.slashings = state.slashings := by
    rw [← shape]
    rfl
  -- Its balance waits as a pending deposit.
  have pendingSum : pendingDepositSum after = pendingDepositSum state + balance.toNat := by
    have queued : after.pendingDeposits (by decide) = pending := by
      rw [← shape]
    rw [pendingDepositSum_of_electra (by decide), pendingDepositSum_of_electra (by decide), queued]
    simp only [appendWithinLimit_data appended, Array.toList_push, pendingAmount, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  clear shape set₁ set₂ inside₂
  refine ⟨?_, fun j => ?_, fun member mem => ?_⟩
  · rw [supplyPotential_add_slashedExcess, supplyPotential_add_slashedExcess,
      slashedBalanceSum_eq_of_slashings slashings, pendingSum]
    have terms := upgradeTerms_add_le (after := after) (state := state) (epoch := epoch)
      (amount := balance.toNat) (by rw [validators, Array.size_set]) inside
      (fun j other => by
        rw [validators, balances]
        simp only [Array.getElem?_set, Ne.symm other, ite_false]
        exact ⟨trivial, trivial⟩)
      (by
        unfold upgradeTermAt
        rw [validators, balances]
        simp only [Array.getElem?_set, ite_true, read, readBalance]
        simpa using upgradeTerm_preActivation (preset := preset) validator balance.toNat epoch
          (waiting validator read))
    omega
  · rw [validators, Array.getElem?_set]
    split
    · rename_i same
      subst same
      rw [read]
      rfl
    · rfl
  · rw [validators] at mem
    rcases Array.mem_or_eq_of_mem_set mem with old | rfl
    · exact .inl old
    · exact .inr rfl

/-- Queueing a compounding excess never raises the potential plus the slashed queue. -/
private theorem queueCompoundingExcess_step {state after : BeaconState preset .pectra}
    -- Queueing the excess of the validator at `index` takes `state` to `after`.
    {index : Nat} (computed : queueCompoundingExcess state (by decide) index = .ok after)
    -- An epoch at which the potential is read.
    (epoch : Nat)
    -- Each effective balance is at most the least balance to activate.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    -- The potential plus the slashed queue does not rise.
    supplyPotential after epoch + slashedExcess after ≤
        supplyPotential state epoch + slashedExcess state ∧
      -- The registry stays.
      after.validators = state.validators := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨validator, read, compounding, queueOk⟩
  · exact ⟨le_rfl, rfl⟩
  · obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps queueOk
    have inside := (Array.getElem?_eq_some_iff.mp read).1
    -- The registry is within its limit, so the index names the position.
    have small : index.toUInt64.toNat = index :=
      toNat_toUInt64_of_lt (BeaconState.registryWithinLimit_of_lt (by decide) state) inside
    by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
    · obtain ⟨insideBalance, lowered⟩ := setBalance_ok (run.loweredOk above)
      have readBalance := getBalance_eq_ok_iff.mp run.balanceOk
      have result : run.result = { state.putBalance _ insideBalance preset.MIN_ACTIVATION_BALANCE
          with pendingDeposits := fun _ => run.pending } := by
        simp only [QueueExcessActiveBalanceRun.result, above, ↓reduceIte, lowered]
      rw [result]
      refine ⟨?_, rfl⟩
      have below := UInt64.lt_iff_toNat_lt.mp above
      -- The excess above the least balance to activate waits as a pending deposit.
      have pendingSum : pendingDepositSum { state.putBalance _ insideBalance
            preset.MIN_ACTIVATION_BALANCE with pendingDeposits := fun _ => run.pending } =
          pendingDepositSum state +
            (run.balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
        rw [pendingDepositSum_of_electra (by decide), pendingDepositSum_of_electra (by decide)]
        simp only [appendWithinLimit_data (run.pendingOk above), Array.toList_push,
          pendingAmount, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
      rw [supplyPotential_add_slashedExcess, supplyPotential_add_slashedExcess, pendingSum]
      have terms := upgradeTerms_add_le (state := state) (epoch := epoch) (index := index)
        (after := { state.putBalance _ insideBalance preset.MIN_ACTIVATION_BALANCE
          with pendingDeposits := fun _ => run.pending })
        (amount := run.balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) rfl inside
        (fun j other => by
          refine ⟨rfl, ?_⟩
          simp only [BeaconState.putBalance, Array.getElem?_set, small]
          rw [ite_eq_right (Ne.symm other)])
        (by
          unfold upgradeTermAt
          simp only [BeaconState.putBalance, Array.getElem?_set, small, ite_true, read]
          rw [small] at readBalance insideBalance
          simp only [readBalance, Option.map_some, Option.getD_some]
          exact upgradeTerm_compounding validator _ epoch compounding
            (capped validator (Array.mem_of_getElem? read)) below)
      have : slashedBalanceSum { state.putBalance _ insideBalance
          preset.MIN_ACTIVATION_BALANCE with pendingDeposits := fun _ => run.pending } =
          slashedBalanceSum state := rfl
      omega
    · have result : run.result = state := by
        simp only [QueueExcessActiveBalanceRun.result, above, ↓reduceIte]
      rw [result]
      exact ⟨le_rfl, rfl⟩

/-- Queueing the validators not yet active never raises the potential plus the slashed queue. -/
private theorem queuePreActivations_le
    -- Two states, and an epoch at which the potential is read.
    {start middle : BeaconState preset .pectra} (epoch : Nat)
    -- Queueing each validator not yet active, in order, takes `start` to `middle`.
    (computed : (preActivationIndices start).foldlM
      (fun state index => queuePreActivation state (by decide) index) start = .ok middle)
    -- Each effective balance is at most the least balance to activate.
    (capped : ∀ validator ∈ start.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    -- The potential plus the slashed queue does not rise.
    supplyPotential middle epoch + slashedExcess middle ≤
        supplyPotential start epoch + slashedExcess start ∧
      -- Each effective balance stays at most the least balance to activate.
      ∀ validator ∈ middle.validators.data,
        validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat := by
  refine (foldlM_ok_invariant_of_mem (xs := preActivationIndices start)
    (P := fun state : BeaconState preset .pectra =>
      supplyPotential state epoch + slashedExcess state ≤
          supplyPotential start epoch + slashedExcess start ∧
        (∀ validator ∈ state.validators.data,
          validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) ∧
        ∀ j : Nat, (state.validators.data[j]?).map Validator.activationEpoch =
          (start.validators.data[j]?).map Validator.activationEpoch)
    ?_ ⟨le_rfl, capped, fun _ => rfl⟩ computed).imp_right And.left
  intro state index after member ⟨bound, least, epochs⟩ step
  -- The validator at the index is still not active.
  obtain ⟨waiting, found, far⟩ := preActivation_waiting
    (BeaconState.RegistryWithinLimit.indexable (start.validators.size_le (by decide))) member
  have still : ∀ validator, state.validators.data[index.toNat]? = some validator →
      validator.activationEpoch = FAR_FUTURE_EPOCH := by
    intro validator read
    have same := epochs index.toNat
    rw [read, found] at same
    simp only [Option.map_some, Option.some.injEq] at same
    rw [same, far]
  obtain ⟨fell, kept, zeroed⟩ := queuePreActivation_step step epoch still
  refine ⟨fell.trans bound, fun validator member => ?_, fun j => (kept j).trans (epochs j)⟩
  rcases zeroed validator member with old | zero
  · exact least validator old
  · rw [zero]
    exact Nat.zero_le _

/-- Queueing the compounding excesses never raises the potential plus the slashed queue. -/
private theorem queueCompoundingExcesses_le {start after : BeaconState preset .pectra}
    -- A list of positions, and an epoch at which the potential is read.
    {indices : List Nat} (epoch : Nat)
    -- Queueing the excess at each position, in order, takes `start` to `after`.
    (computed : indices.foldlM
      (fun state index => queueCompoundingExcess state (by decide) index) start = .ok after)
    -- Each effective balance is at most the least balance to activate.
    (capped : ∀ validator ∈ start.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    -- The potential plus the slashed queue does not rise.
    supplyPotential after epoch + slashedExcess after ≤
      supplyPotential start epoch + slashedExcess start :=
  (foldlM_ok_invariant
    (fun state : BeaconState preset .pectra =>
      supplyPotential state epoch + slashedExcess state ≤
          supplyPotential start epoch + slashedExcess start ∧
        ∀ validator ∈ state.validators.data,
          validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat)
    (fun _ _ _ ⟨bound, least⟩ step => by
      obtain ⟨fell, kept⟩ := queueCompoundingExcess_step step epoch least
      exact ⟨fell.trans bound, by rw [kept]; exact least⟩)
    ⟨le_rfl, capped⟩ computed).1

/-- The upgrade to Electra raises the supply potential by at most what it queues when slashed.

The caps of the preset are assumed in order, and each effective balance within its cap. -/
private theorem upgradeToElectra_supplyPotential_le {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (caps : CapOrder preset)
    (capped : EffectiveBalancesCapped pre) (computed : upgradeToElectra config pre = .ok after)
    (epoch : Nat) :
    supplyPotential after epoch ≤ supplyPotential pre epoch + slashedExcess pre := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  -- Before Electra each effective balance is at most the least balance to activate.
  have least : ∀ validator ∈ pre.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat := by
    intro validator member
    have cap := UInt64.le_iff_toNat_le.mp (capped validator member)
    have order := UInt64.le_iff_toNat_le.mp caps.activation
    simp only [maxEffectiveBalanceAtFork, show ¬Fork.pectra ≤ Fork.dencun by decide,
      ↓reduceIte] at cap
    omega
  have first := queuePreActivations_le epoch queued least
  have second := queueCompoundingExcesses_le epoch compounded first.2
  -- The fields carry over, with no pending deposit yet.
  refine (Nat.le_add_right _ _).trans (second.trans (first.1.trans (Nat.add_le_add
    (supplyPotential_le_of_kept rfl rfl rfl ?_ epoch) (slashedExcess_eq_of_kept rfl rfl).le)))
  exact Nat.le_of_eq rfl

/-- The upgrade to PQ does not raise the share of a validator.

A registered validator keeps its epochs.

Another one only lowers its exit epoch, and its withdrawable epoch unless slashed. -/
private theorem potentialShare_le_of_pqMigrated {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} {validator migrated : Validator}
    (holds : PqMigrated config pre index validator migrated) (balance epoch : Nat) :
    potentialShare migrated balance epoch ≤ potentialShare validator balance epoch := by
  unfold PqMigrated at holds
  split at holds
  · rw [holds]
    simp only [potentialShare, Nat.le_refl]
  · obtain ⟨-, rfl⟩ := holds
    -- The lower exit epoch is unset only if the old one was, and the withdrawable one only falls.
    have exitFar : min validator.exitEpoch (getCurrentEpoch pre) = FAR_FUTURE_EPOCH →
        validator.exitEpoch = FAR_FUTURE_EPOCH := fun far =>
      UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
        have := validator.exitEpoch.toNat_lt
        change validator.exitEpoch.toNat ≤ 2 ^ 64 - 1
        omega)) (far ▸ (Std.min_le_left : min validator.exitEpoch (getCurrentEpoch pre) ≤
          validator.exitEpoch))
    unfold potentialShare
    dsimp only
    by_cases slashed : validator.slashed
    · simp [slashed]
    · have lower := UInt64.le_iff_toNat_le.mp (Std.min_le_left : min validator.withdrawableEpoch
        (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) ≤
          validator.withdrawableEpoch)
      simp only [slashed, Bool.false_eq_true, ↓reduceIte]
      by_cases old : validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
          validator.withdrawableEpoch.toNat ≤ epoch
      · -- The old share is the balance, and so is the new one.
        rw [ite_eq_left old, ite_eq_left ⟨fun far => old.1 (exitFar far), by omega⟩]
      · rw [ite_eq_right old]
        split
        · exact Nat.le_max_left _ _
        · exact Nat.le_refl _

/-- The upgrade to the next fork raises the supply potential at any epoch by at most one amount.

That amount is what the upgrade to Electra queues for slashed validators, and zero otherwise.

The state is assumed shaped, and the caps of the preset in order. -/
theorem upgradeNext_supplyPotential_le {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (caps : CapOrder preset) (shaped : Shaped pre.state)
    (computed : upgradeNext config checks pre = .ok next) (epoch : Nat) :
    supplyPotential next.val.state epoch ≤ supplyPotential pre.state epoch +
      if pre.fork = .dencun then slashedExcess pre.state else 0 := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- The upgrade to Altair carries the registry, the balances and the slashings.
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, balances, -⟩ := upgradeToAltair_spec upgraded
    obtain ⟨middle, folded, committee, shape⟩ := upgradeToAltair_ok upgraded
    obtain ⟨participation, rfl, -⟩ := foldlM_translateAttestation folded
    refine (supplyPotential_le_of_kept validators balances (by subst shape; rfl) ?_ epoch).trans
      (Nat.le_add_right _ _)
    rw [pendingDepositSum_of_lt (by decide), pendingDepositSum_of_lt (by decide)]
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact (supplyPotential_le_of_kept rfl rfl rfl (Nat.le_of_eq rfl) epoch).trans
      (Nat.le_add_right _ _)
  -- The upgrade to Electra queues balances, and only those of slashed validators are new.
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simpa using upgradeToElectra_supplyPotential_le caps shaped.capped upgraded epoch
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    exact (supplyPotential_le_of_kept rfl rfl rfl (Nat.le_of_eq rfl) epoch).trans
      (Nat.le_add_right _ _)
  -- The upgrade to Gloas can only remove pending deposits, when it funds builders from them.
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    unfold upgradeToGloas at upgraded
    obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨builders, pending, rfl⟩, funded⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    have empty : builderBalanceSum { upgradeGloasFields config state root with
        ptcWindow := fun _ => window } (by decide) = 0 := rfl
    rw [empty, Nat.zero_add] at funded
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    obtain ⟨validators, balances, -⟩ := upgradeGloasFields_lists (config := config) state root
    refine supplyPotential_le_of_kept (state := state) ?_ ?_ ?_ ?_ epoch
    · exact validators
    · exact balances
    · rfl
    refine (pendingDepositSum_of_electra (fork := .glamsterdam) (by decide)).trans_le ?_
    rw [pendingDepositSum_of_electra (state := state) (by decide)]
    exact Nat.le_trans (Nat.le_add_left _ _) funded
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, balances, -⟩ := upgradeHezeFields_lists (config := config) state
    exact (supplyPotential_le_of_kept validators balances rfl (Nat.le_of_eq rfl) epoch).trans
      (Nat.le_add_right _ _)
  -- The upgrade to PQ carries the balances, the pending deposits and the slashings.
  --
  -- It only lowers the exit and withdrawable epochs of a validator, so no share grows.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, upgraded, rfl⟩ := computed
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    have size := upgradeToPq_validators_size upgraded
    have shares : ∀ j : Nat, ((after.validators.data[j]?).map fun validator =>
        potentialShare validator ((after.balances.data[j]?).map UInt64.toNat |>.getD 0) epoch).getD
          0 ≤ ((state.validators.data[j]?).map fun validator =>
        potentialShare validator ((state.balances.data[j]?).map UInt64.toNat |>.getD 0) epoch).getD
          0 := by
      intro j
      have balances : after.balances.data = state.balances.data := by
        obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
        rfl
      rw [balances]
      cases found : state.validators.data[j]? with
      | none =>
        have missing : after.validators.data[j]? = none :=
          Array.getElem?_eq_none (by have := Array.getElem?_eq_none_iff.mp found; omega)
        simp [missing]
      | some validator =>
        obtain ⟨migrated, found', holds⟩ := upgradeToPq_validator upgraded found
        rw [found']
        exact potentialShare_le_of_pqMigrated holds _ _
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    unfold supplyPotential
    refine Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq rfl) (Nat.le_of_eq ?_)) ?_
    · rw [pendingDepositSum_of_electra (show Fork.pectra ≤ .pq by decide),
        pendingDepositSum_of_electra (show Fork.pectra ≤ .hegota by decide)]
      simp only [upgradePqFields, computePendingDeposits, pendingAmount, Array.toList_map,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro deposit _
      simp only [Function.comp_apply]
      split <;> rfl
    · rw [size]
      exact sum_map_le_sum_map fun j _ => shares j
  all_goals simp only [upgradeNext] at computed; cases computed

/-- An upgrade before Deneb keeps the balances that the upgrade to Electra would queue. -/
private theorem upgradeNext_slashedExcess_eq {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (early : pre.fork < .dencun) (computed : upgradeNext config checks pre = .ok next) :
    slashedExcess next.val.state = slashedExcess pre.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, balances, -⟩ := upgradeToAltair_spec upgraded
    exact slashedExcess_eq_of_kept validators balances
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact slashedExcess_eq_of_kept rfl rfl
  -- From Deneb the fork is not early, and the forks of the execution layer have no upgrade.
  all_goals first
    | exact absurd early (by dsimp only; decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- The upgrades due at a slot raise the supply potential at any epoch by at most one amount.

Before Electra it is what the upgrade to Electra queues for slashed validators.

From Electra it is zero.

The upgrades before Electra keep the registry and the balances, so they keep that amount.

The state is assumed shaped, and the caps of the preset in order. -/
theorem processUpgrades_supplyPotential_le {forked after : ForkedBeaconState preset}
    (caps : CapOrder preset) (shaped : Shaped forked.state)
    (computed : processUpgrades config checks forked = .ok after) (epoch : Nat) :
    supplyPotential after.state epoch ≤ supplyPotential forked.state epoch +
      if forked.fork < .pectra then slashedExcess forked.state else 0 := by
  -- Before Electra the bound also counts the balances that the upgrade to Electra would queue.
  have bounded := processUpgrades_induction
    (property := fun state => Shaped state.state ∧
      supplyPotential state.state epoch +
          (if state.fork < .pectra then slashedExcess state.state else 0) ≤
        supplyPotential forked.state epoch +
          if forked.fork < .pectra then slashedExcess forked.state else 0)
    (fun {pre post} ⟨held, bound⟩ stepOk => by
      refine ⟨upgradeNext_shaped caps stepOk held, Nat.le_trans ?_ bound⟩
      have rise := upgradeNext_supplyPotential_le caps held stepOk epoch
      have forward := post.property
      by_cases dencun : pre.fork = .dencun
      -- The upgrade to Electra queues those balances, and none is counted after it.
      · have later : ¬post.val.fork < .pectra := by
          have after : Fork.dencun < post.val.fork := dencun ▸ forward
          revert after
          generalize post.val.fork = fork
          cases fork <;> decide
        rw [ite_eq_left dencun] at rise
        rw [ite_eq_right later, ite_eq_left (by rw [dencun]; decide)]
        omega
      · rw [ite_eq_right dencun] at rise
        by_cases early : pre.fork < .dencun
        -- An upgrade before Deneb keeps those balances.
        · have same := upgradeNext_slashedExcess_eq early stepOk
          have electra : pre.fork < .pectra :=
            Nat.lt_trans early (by decide : Fork.dencun < Fork.pectra)
          rw [ite_eq_left electra]
          split <;> omega
        -- From Electra none is counted.
        · have electra : ¬pre.fork < .pectra := by
            revert early dencun
            generalize pre.fork = fork
            cases fork <;> decide
          have later : ¬post.val.fork < .pectra := fun lt => electra (Nat.lt_trans forward lt)
          rw [ite_eq_right electra, ite_eq_right later]
          omega)
    ⟨shaped, le_rfl⟩ computed
  exact (Nat.le_add_right _ _).trans bounded.2

/-- What the upgrade to Electra would queue for the slashed validators is at most the balances.

Each validator has a balance. -/
theorem slashedExcess_le_balanceSum {fork : Fork} {state : BeaconState preset fork}
    (matched : BalancesMatch state) : slashedExcess state ≤ balanceSum state := by
  have balances : balanceSum state = ((List.range state.validators.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0).sum := by
    unfold balanceSum
    rw [← matched]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i first second
      simp [Array.getElem?_eq_getElem (by simpa using first)]
  rw [balances]
  unfold slashedExcess
  -- Each validator queues at most its balance.
  refine sum_map_le_sum_map fun j _ => ?_
  cases state.validators.data[j]? with
  | none => exact Nat.zero_le _
  | some validator =>
    simp only [Option.map_some, Option.getD_some]
    unfold slashedQueued
    split
    · split
      · exact Nat.le_refl _
      · split <;> omega
    · exact Nat.zero_le _

end EthLib.Consensus
