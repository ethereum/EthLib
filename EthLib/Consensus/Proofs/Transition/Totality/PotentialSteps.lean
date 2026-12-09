module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.ValidatorStep
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: the steps of a block move the supply potential

Each share of the supply potential reads one validator and its balance.

A raised balance raises its share by at most the amount, and a lowered one does not raise it.

A validator that starts to exit or changes its credentials keeps a share at most as large.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The share of the validator at a position of the registry, at an epoch.

A position past the registry has none. -/
def potentialShareAt (state : BeaconState preset fork) (epoch j : Nat) : Nat :=
  ((state.validators.data[j]?).map fun validator =>
    potentialShare validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD 0

/-- The supply potential is the slashed balances, the pending deposits and the shares. -/
theorem supplyPotential_eq (state : BeaconState preset fork) (epoch : Nat) :
    supplyPotential state epoch = slashedBalanceSum state + pendingDepositSum state +
      ((List.range state.validators.data.size).map (potentialShareAt state epoch)).sum := rfl

/-- A share rises by at most the rise of its balance. -/
theorem potentialShare_le_add (validator : Validator) (balance raised epoch : Nat) :
    potentialShare validator raised epoch ≤
      potentialShare validator balance epoch + (raised - balance) := by
  unfold potentialShare
  split
  · omega
  · split <;> omega

/-- A sum over the first positions, where all but one term fall, and that one moves by a bound.

The term at that position may also give up an amount, when the position is counted. -/
private theorem sum_range_le_of_one {f g : Nat → Nat} {i c d : Nat}
    (others : ∀ j, j ≠ i → g j ≤ f j) (here : g i + c ≤ f i + d) :
    ∀ n, ((List.range n).map g).sum + (if i < n then c else 0) ≤
      ((List.range n).map f).sum + (if i < n then d else 0)
  | 0 => by simp
  | n + 1 => by
    have earlier := sum_range_le_of_one others here n
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases at_i : n = i
    · subst at_i
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero, Nat.lt_add_one] at earlier ⊢
      omega
    · have other := others n at_i
      by_cases below : i < n
      · simp only [below, ↓reduceIte, Nat.lt_succ_of_lt below] at earlier ⊢
        omega
      · have outside : ¬ i < n + 1 := by omega
        simp only [below, outside, ↓reduceIte, Nat.add_zero] at earlier ⊢
        omega

/-- Two registries of one size, whose shares fall at all but one position.

The share at that position may rise by a bound, net of an amount it gives up. -/
theorem shares_le_of_one {a b : BeaconState preset fork} {epoch i c d : Nat}
    (size : b.validators.data.size = a.validators.data.size)
    (others : ∀ j, j ≠ i → potentialShareAt b epoch j ≤ potentialShareAt a epoch j)
    (here : potentialShareAt b epoch i + c ≤ potentialShareAt a epoch i + d)
    (inside : i < a.validators.data.size ∨ c = 0) :
    ((List.range b.validators.data.size).map (potentialShareAt b epoch)).sum + c ≤
      ((List.range a.validators.data.size).map (potentialShareAt a epoch)).sum + d := by
  have summed := sum_range_le_of_one others here a.validators.data.size
  rw [size]
  by_cases below : i < a.validators.data.size
  · simpa only [below, ↓reduceIte] using summed
  · simp only [below, ↓reduceIte, Nat.add_zero] at summed
    rcases inside with inside | rfl
    · exact absurd inside below
    · omega

/-- Replacing one balance raises the supply potential by at most the rise of that balance. -/
theorem supplyPotential_putBalance (s : BeaconState preset fork) {i : Nat}
    (inside : i < s.balances.data.size) (balance : Gwei) (epoch : Nat) :
    supplyPotential (s.putBalance i inside balance) epoch ≤
      supplyPotential s epoch + (balance.toNat - s.balances.data[i].toNat) := by
  rw [supplyPotential_eq, supplyPotential_eq]
  have shares := shares_le_of_one (a := s) (b := s.putBalance i inside balance) (epoch := epoch)
    (i := i) (c := 0) (d := balance.toNat - s.balances.data[i].toNat) rfl
    (fun j apart => by
      unfold potentialShareAt
      simp only [BeaconState.putBalance, Array.getElem?_set_ne inside (Ne.symm apart)]
      exact Nat.le_refl _)
    (by
      unfold potentialShareAt
      simp only [BeaconState.putBalance, Array.getElem?_set_self inside, Option.map_some,
        Option.getD_some, Array.getElem?_eq_getElem inside, Nat.add_zero]
      cases s.validators.data[i]? with
      | none => exact Nat.zero_le _
      | some validator => exact potentialShare_le_add validator _ _ epoch)
    (.inr rfl)
  have same : slashedBalanceSum (s.putBalance i inside balance) + pendingDepositSum
      (s.putBalance i inside balance) = slashedBalanceSum s + pendingDepositSum s := rfl
  omega

/-! ## The rise of the supply potential along a block -/

/-- The facts about a state that the steps of a block keep, at the epoch of the block. -/
structure PotentialShape (epoch : Nat) (s : BeaconState preset fork) : Prop where
  /-- Each validator has a balance. -/
  matched : BalancesMatch s
  /-- Each effective balance is at most the cap of its validator. -/
  capped : EffectiveBalancesCapped s
  /-- Each slashed validator has an exit. -/
  exiting : SlashedExitAssigned s
  /-- The state is at the epoch. -/
  current : (getCurrentEpoch s).toNat = epoch

/-- A step raises the supply potential by at most an amount, plus a share of the slashed balances.

The share is the rise of the slashed balances over the whistleblower quotient.

From a state with a property, the step keeps it and does not lower the slashed balances. -/
def PotentialRiseOn (P : BeaconState preset fork → Prop) (epoch amount : Nat)
    (a b : BeaconState preset fork) : Prop :=
  P a → P b ∧ slashedBalanceSum a ≤ slashedBalanceSum b ∧
    supplyPotential b epoch ≤ supplyPotential a epoch + amount +
      (slashedBalanceSum b - slashedBalanceSum a) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat

/-- A step of a block raises the supply potential by at most an amount, keeping the facts. -/
abbrev PotentialRise (epoch amount : Nat) (a b : BeaconState preset fork) : Prop :=
  PotentialRiseOn (PotentialShape epoch) epoch amount a b

section Rise

variable {P : BeaconState preset fork → Prop}

theorem PotentialRiseOn.refl (epoch : Nat) (a : BeaconState preset fork) :
    PotentialRiseOn P epoch 0 a a :=
  fun shape => ⟨shape, Nat.le_refl _, by simp⟩

theorem PotentialRiseOn.trans {epoch one two : Nat} {a b c : BeaconState preset fork}
    (first : PotentialRiseOn P epoch one a b) (second : PotentialRiseOn P epoch two b c) :
    PotentialRiseOn P epoch (one + two) a c := by
  intro shape
  obtain ⟨middle, low, bound⟩ := first shape
  obtain ⟨last, low', bound'⟩ := second middle
  refine ⟨last, Nat.le_trans low low', ?_⟩
  have floors := Nat.div_add_div_le_add_div (x := slashedBalanceSum b - slashedBalanceSum a)
    (y := slashedBalanceSum c - slashedBalanceSum b)
    (z := (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
  have sum : slashedBalanceSum b - slashedBalanceSum a +
      (slashedBalanceSum c - slashedBalanceSum b) =
      slashedBalanceSum c - slashedBalanceSum a := by omega
  rw [sum] at floors
  omega

theorem PotentialRiseOn.mono {epoch small large : Nat} {a b : BeaconState preset fork}
    (rise : PotentialRiseOn P epoch small a b) (le : small ≤ large) :
    PotentialRiseOn P epoch large a b :=
  fun shape => by
    obtain ⟨kept, low, bound⟩ := rise shape
    exact ⟨kept, low, by omega⟩

/-- A step that keeps the facts and the slashed balances, and raises the potential by an amount. -/
theorem PotentialRiseOn.of_le {epoch amount : Nat} {a b : BeaconState preset fork}
    (slashings : b.slashings = a.slashings)
    (le : P a → P b ∧
      supplyPotential b epoch ≤ supplyPotential a epoch + amount) :
    PotentialRiseOn P epoch amount a b := by
  intro shape
  have same := slashedBalanceSum_eq_of_slashings slashings
  obtain ⟨kept, bound⟩ := le shape
  refine ⟨kept, Nat.le_of_eq same.symm, ?_⟩
  rw [same, Nat.sub_self, Nat.zero_div, Nat.add_zero]
  exact bound

/-- A fold raises the supply potential by at most the sum of the amounts of its steps. -/
theorem PotentialRiseOn.foldlM {epoch : Nat} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε _} {amount : α → Nat}
    (each : ∀ a x b, step a x = .ok b → PotentialRiseOn P epoch (amount x) a b) {items : List α}
    {a b : BeaconState preset fork} (computed : items.foldlM step a = .ok b) :
    PotentialRiseOn P epoch ((items.map amount).sum) a b := by
  simpa using foldlM_ok_weighted (fun s c => PotentialRiseOn P epoch c a s) amount
    (fun _ x _ _ held ok => held.trans (each _ x _ ok)) (c := 0)
    (PotentialRiseOn.refl (P := P) epoch a)
    computed

/-- A fold of steps that each raise nothing raises nothing. -/
theorem PotentialRiseOn.foldlM_zero {epoch : Nat} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ a x b, step a x = .ok b → PotentialRiseOn P epoch 0 a b) {items : List α}
    {a b : BeaconState preset fork} (computed : items.foldlM step a = .ok b) :
    PotentialRiseOn P epoch 0 a b := by
  have := PotentialRiseOn.foldlM (amount := fun _ => 0) each computed
  simpa using this

end Rise

/-- A step that keeps the registry, the balances, the slot, the slashings and the pending deposits.
-/
theorem PotentialRise.of_same {epoch : Nat} {a b : BeaconState preset fork}
    (validators : b.validators = a.validators) (balances : b.balances = a.balances)
    (slot : b.slot = a.slot) (slashings : b.slashings = a.slashings)
    (pending : b.pendingDeposits = a.pendingDeposits) : PotentialRise epoch 0 a b := by
  refine PotentialRiseOn.of_le slashings fun shape => ⟨⟨?_, ?_, ?_, ?_⟩, Nat.le_of_eq ?_⟩
  · unfold BalancesMatch
    rw [validators, balances]
    exact shape.matched
  · unfold EffectiveBalancesCapped
    rw [validators]
    exact shape.capped
  · exact shape.exiting.of_validators_eq (by rw [validators])
  · rw [← shape.current]
    simp only [getCurrentEpoch, slot]
  · unfold supplyPotential slashedBalanceSum pendingDepositSum potentialShare
    rw [validators, balances, slashings, pending, Nat.add_zero]

/-! ## Balances -/

/-- Replacing a balance keeps the facts of a block. -/
theorem PotentialShape.putBalance {epoch : Nat} {s : BeaconState preset fork} {i : Nat}
    (inside : i < s.balances.data.size) (balance : Gwei) (shape : PotentialShape epoch s) :
    PotentialShape epoch (s.putBalance i inside balance) :=
  ⟨by simpa [BalancesMatch, BeaconState.putBalance] using shape.matched, shape.capped,
    shape.exiting, shape.current⟩

/-! ## The facts of a block along its steps -/

/-- A frame that keeps the registry keeps the facts of a block. -/
theorem PotentialShape.of_frame {epoch : Nat} {a b : BeaconState preset fork} (frame : Frame a b)
    (validators : b.validators = a.validators) (shape : PotentialShape epoch a) :
    PotentialShape epoch b := by
  refine ⟨frame.balancesMatch shape.matched, ?_, ?_, ?_⟩
  · unfold EffectiveBalancesCapped
    rw [validators]
    exact shape.capped
  · exact shape.exiting.of_validators_eq (by rw [validators])
  · rw [← shape.current]
    simp only [getCurrentEpoch, frame.slot]

/-- A frame that keeps the caps keeps the facts of a block, when the withdrawal delay is positive.

A validator slashed in the step starts an exit, and so does a slashed one that joins the registry.
-/
theorem PotentialShape.of_capStep {epoch : Nat} {a b : BeaconState preset fork}
    (frame : Frame a b) (cap : CapStep config a b)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (shape : PotentialShape epoch a) : PotentialShape epoch b := by
  refine ⟨frame.balancesMatch shape.matched, cap.capped shape.capped,
    cap.slashed_exit_assigned delay shape.exiting, ?_⟩
  · rw [← shape.current]
    simp only [getCurrentEpoch, frame.slot]

/-! ## Validators -/

/-- Replacing a validator by one with a share at most as large does not raise the potential. -/
theorem supplyPotential_putValidator (s : BeaconState preset fork) {i : Nat}
    (inside : i < s.validators.data.size) (validator : Validator) (epoch : Nat)
    (le : ∀ balance, potentialShare validator balance epoch ≤
      potentialShare s.validators.data[i] balance epoch) :
    supplyPotential (s.putValidator i inside validator) epoch ≤ supplyPotential s epoch := by
  rw [supplyPotential_eq, supplyPotential_eq]
  have shares := shares_le_of_one (a := s) (b := s.putValidator i inside validator)
    (epoch := epoch) (i := i) (c := 0) (d := 0)
    (by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set])
    (fun j apart => by
      unfold potentialShareAt
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_ne inside (Ne.symm apart)]
      exact Nat.le_refl _)
    (by
      unfold potentialShareAt
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self inside, Array.getElem?_eq_getElem inside, Option.map_some,
        Option.getD_some, Nat.add_zero]
      exact le _)
    (.inr rfl)
  have same : slashedBalanceSum (s.putValidator i inside validator) + pendingDepositSum
      (s.putValidator i inside validator) = slashedBalanceSum s + pendingDepositSum s := rfl
  omega

/-- A validator without an exit has a share at least that of any record with its flag and stake. -/
theorem potentialShare_le_of_far {old new : Validator} (far : old.exitEpoch = FAR_FUTURE_EPOCH)
    (slashed : new.slashed = old.slashed) (effective : new.effectiveBalance = old.effectiveBalance)
    (balance epoch : Nat) :
    potentialShare new balance epoch ≤ potentialShare old balance epoch := by
  unfold potentialShare
  rw [slashed, effective]
  split
  · exact Nat.le_refl _
  · simp only [far, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    split <;> omega

/-- A record with the same flag, epochs of exit and stake has the same share. -/
theorem potentialShare_congr {old new : Validator} (slashed : new.slashed = old.slashed)
    (exit : new.exitEpoch = old.exitEpoch)
    (withdrawable : new.withdrawableEpoch = old.withdrawableEpoch)
    (effective : new.effectiveBalance = old.effectiveBalance) (balance epoch : Nat) :
    potentialShare new balance epoch = potentialShare old balance epoch := by
  unfold potentialShare
  rw [slashed, exit, withdrawable, effective]

/-- An exit changes one validator, keeps the rest of the potential, and does not raise it. -/
theorem initiateValidatorExit_facts {s t : BeaconState preset fork} {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) (epoch : Nat) :
    t.balances = s.balances ∧ t.slashings = s.slashings ∧
      t.pendingDeposits = s.pendingDeposits ∧
      t.validators.data.size = s.validators.data.size ∧
      (∀ j, j ≠ i.toNat → t.validators.data[j]? = s.validators.data[j]?) ∧
      (∀ old, s.validators.data[i.toNat]? = some old → ∃ new,
        t.validators.data[i.toNat]? = some new ∧ new.slashed = old.slashed ∧
          new.effectiveBalance = old.effectiveBalance) ∧
      supplyPotential t epoch ≤ supplyPotential s epoch := by
  obtain ⟨validator, found, ⟨-, rfl⟩ |
    ⟨far, queued, exitEpoch, withdrawableEpoch, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun old read => ⟨old, read, rfl, rfl⟩,
      Nat.le_refl _⟩
  obtain ⟨left, earliest, rfl⟩ := exitQueue_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  obtain ⟨_, stored⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  refine ⟨rfl, rfl, rfl, by simp [BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set], fun j apart => ?_, fun old read => ?_, ?_⟩
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    exact Array.getElem?_set_ne inside (Ne.symm apart)
  · have same : old = validator := by
      rw [Array.getElem?_eq_getElem inside] at read
      exact (Option.some.inj read).symm.trans stored
    subst same
    refine ⟨{ old with exitEpoch, withdrawableEpoch }, ?_, rfl, rfl⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    exact Array.getElem?_set_self inside
  · refine (supplyPotential_putValidator _ inside _ epoch fun balance => ?_).trans
      (Nat.le_of_eq rfl)
    have same : ({ s with exitBalanceToConsume := left, earliestExitEpoch := earliest } :
        BeaconState preset fork).validators.data[i.toNat] = validator := stored
    rw [same]
    exact potentialShare_le_of_far (new := { validator with exitEpoch, withdrawableEpoch }) far rfl
      rfl balance epoch

/-- Raising a balance keeps the registry and the slashings, and raises the potential by the amount.
-/
theorem increaseBalance_potential {s t : BeaconState preset fork} {i : ValidatorIndex} {d : Gwei}
    (ok : increaseBalance s i d = .ok t) (epoch : Nat) :
    t.validators = s.validators ∧ t.slashings = s.slashings ∧
      t.pendingDeposits = s.pendingDeposits ∧
      supplyPotential t epoch ≤ supplyPotential s epoch + d.toNat := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  refine ⟨rfl, rfl, rfl, ?_⟩
  have bound := supplyPotential_putBalance s inside (s.balances.data[i.toNat] + d) epoch
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits] at bound
  omega

/-- Lowering a balance keeps the registry and the slashings, and does not raise the potential. -/
theorem decreaseBalance_potential {s t : BeaconState preset fork} {i : ValidatorIndex} {d : Gwei}
    (ok : decreaseBalance s i d = .ok t) (epoch : Nat) :
    t.validators = s.validators ∧ t.slashings = s.slashings ∧
      t.pendingDeposits = s.pendingDeposits ∧
      supplyPotential t epoch ≤ supplyPotential s epoch := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  refine ⟨rfl, rfl, rfl, ?_⟩
  have bound := supplyPotential_putBalance s inside
    (Uint64.saturatingSub s.balances.data[i.toNat] d) epoch
  rw [Uint64.toNat_saturatingSub] at bound
  omega

/-- Raising a balance raises the supply potential by at most the amount. -/
theorem potentialRise_increaseBalance {epoch : Nat} {s t : BeaconState preset fork}
    {i : ValidatorIndex} {d : Gwei} (ok : increaseBalance s i d = .ok t) :
    PotentialRise epoch d.toNat s t := by
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  exact PotentialRiseOn.of_le rfl fun shape =>
    ⟨shape.putBalance inside _, (increaseBalance_potential ok epoch).2.2.2⟩

/-- Lowering a balance does not raise the supply potential. -/
theorem potentialRise_decreaseBalance {epoch : Nat} {s t : BeaconState preset fork}
    {i : ValidatorIndex} {d : Gwei} (ok : decreaseBalance s i d = .ok t) :
    PotentialRise epoch 0 s t := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  exact PotentialRiseOn.of_le rfl fun shape =>
    ⟨shape.putBalance inside _, (decreaseBalance_potential ok epoch).2.2.2⟩

/-! ## Slashings -/

/-- A slashing of a slashable validator moves its share to the slashed balances.

It then pays at most the whistleblower reward, which is its effective balance over the quotient.
-/
theorem slashValidator_potential {a b : BeaconState preset fork} {i : ValidatorIndex}
    {whistleblower : Option ValidatorIndex} {validator : Validator} {epoch : Nat}
    (current : (getCurrentEpoch a).toNat = epoch) (found : getValidator a i = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch a) = true)
    (ok : slashValidator config a i whistleblower = .ok b) :
    slashedBalanceSum a ≤ slashedBalanceSum b ∧
      supplyPotential b epoch ≤ supplyPotential a epoch +
        (slashedBalanceSum b - slashedBalanceSum a) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  obtain ⟨balances, slashingsKept, -, size, others, atIndex, -⟩ :=
    initiateValidatorExit_facts run.exitedOk epoch
  obtain ⟨inside, stored⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  -- The validator read after the exit has the flag and the stake of the one before.
  obtain ⟨exited, exitedRead, exitedSlashed, exitedEffective⟩ :=
    atIndex validator (by rw [Array.getElem?_eq_getElem inside, stored])
  have readBack : exited = run.validator := by
    have read := run.validatorOk
    unfold getValidator at read
    rw [exitedRead] at read
    exact Except.ok.inj read
  subst readBack
  -- The slashable validator has no slashed flag and is before its withdrawable epoch.
  simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_true_eq] at slashable
  obtain ⟨⟨unslashed, -⟩, early⟩ := slashable
  have early : epoch < validator.withdrawableEpoch.toNat := by
    rw [← current]
    exact UInt64.lt_iff_toNat_lt.mp early
  -- Its share covers its effective balance.
  have covers : validator.effectiveBalance.toNat ≤ potentialShareAt a epoch i.toNat := by
    unfold potentialShareAt potentialShare
    rw [Array.getElem?_eq_getElem inside, stored]
    simp only [Option.map_some, Option.getD_some, unslashed, Bool.false_eq_true, ↓reduceIte]
    have notWithdrawable : ¬ (validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        validator.withdrawableEpoch.toNat ≤ epoch) := fun ⟨_, late⟩ => by omega
    simp only [notWithdrawable, ↓reduceIte]
    exact Nat.le_max_right _ _
  obtain ⟨markedInside, markedEq⟩ := setValidator_ok run.markedOk
  -- The marked validator has no share, and every other share is that before the slashing.
  have shares : ((List.range run.marked.validators.data.size).map
      (potentialShareAt run.marked epoch)).sum + validator.effectiveBalance.toNat ≤
      ((List.range a.validators.data.size).map (potentialShareAt a epoch)).sum + 0 := by
    refine shares_le_of_one (i := i.toNat) ?_ (fun j apart => ?_) ?_ (.inl inside)
    · rw [markedEq]
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, size]
    · unfold potentialShareAt
      rw [markedEq]
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_ne markedInside (Ne.symm apart), others j apart, balances]
      exact Nat.le_refl _
    · have zero : potentialShareAt run.marked epoch i.toNat = 0 := by
        unfold potentialShareAt
        rw [markedEq]
        simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Array.getElem?_set_self markedInside, potentialShare]
      rw [zero]
      omega
  -- The slashed balances rise by the effective balance of the validator.
  have readOk := run.slashedOk
  have writeOk := run.slashingsOk
  have nonzero : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0 := by
    intro zero
    simp [readCircular, zero] at readOk
  simp only [readCircular, nonzero, ↓reduceDIte, Except.ok.injEq] at readOk
  simp only [writeCircularRooted, nonzero, ↓reduceDIte, Except.ok.injEq] at writeOk
  obtain ⟨_, totalNat⟩ := Base.Uint64.addChecked_ok_iff.mp run.totalOk
  have markedSlashings : run.marked.slashings = a.slashings := by
    rw [markedEq]
    exact slashingsKept
  obtain ⟨written, writtenEq⟩ : ∃ w : BeaconState preset fork,
      w = { run.marked with slashings := run.slashings } := ⟨_, rfl⟩
  have summed :
      slashedBalanceSum written + run.slashed.toNat = slashedBalanceSum a + run.total.toNat := by
    subst writtenEq
    unfold slashedBalanceSum
    show (run.slashings.elements.toList.map (·.toNat)).sum + _ = _
    rw [← writeOk, ← readOk, markedSlashings]
    simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toList_set, List.map_set]
    have moved := sum_set_add (l := a.slashings.elements.toList.map (·.toNat))
      (i := (getCurrentEpoch a % preset.EPOCHS_PER_SLASHINGS_VECTOR).toNat)
      (by simp only [List.length_map, Vector.length_toList]; exact toNat_mod_lt nonzero)
      run.total.toNat
    simpa using moved
  rw [← exitedEffective] at shares
  have writtenFields : written.validators = run.marked.validators ∧
      written.balances = run.marked.balances ∧
      written.pendingDeposits = run.marked.pendingDeposits := by
    subst writtenEq
    exact ⟨rfl, rfl, rfl⟩
  have writtenPotential : supplyPotential written epoch + run.validator.effectiveBalance.toNat ≤
      supplyPotential a epoch + (slashedBalanceSum written - slashedBalanceSum a) := by
    rw [supplyPotential_eq, supplyPotential_eq]
    have pending : pendingDepositSum written = pendingDepositSum a := by
      unfold pendingDepositSum
      rw [writtenFields.2.2, show run.marked.pendingDeposits = a.pendingDeposits by
        rw [markedEq]
        exact (initiateValidatorExit_facts run.exitedOk epoch).2.2.1]
    have sameShares : ((List.range written.validators.data.size).map
        (potentialShareAt written epoch)).sum =
        ((List.range run.marked.validators.data.size).map
          (potentialShareAt run.marked epoch)).sum := by
      unfold potentialShareAt
      rw [writtenFields.1, writtenFields.2.1]
    omega
  -- The rest pays the proposer and the whistleblower, and cancels payments of builders.
  have lowered := decreaseBalance_potential (s := written) (by
    subst writtenEq
    exact run.loweredOk) epoch
  have raised := increaseBalance_potential run.raisedOk epoch
  have last := increaseBalance_potential run.lastOk epoch
  have finalSlashings : b.slashings = run.slashings := by
    rw [done, run.result_writes]
    rw [last.2.1, raised.2.1, lowered.2.1, writtenEq]
  have finalPotential : supplyPotential b epoch = supplyPotential run.last epoch := by
    rw [done, run.result_writes]
    rfl
  have slashedB : slashedBalanceSum b = slashedBalanceSum written := by
    subst writtenEq
    exact slashedBalanceSum_eq_of_slashings finalSlashings
  have share := proposerShare_le run.rewardOk
  have difference : (run.validator.effectiveBalance /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT - run.reward).toNat =
      (run.validator.effectiveBalance /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat - run.reward.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr share)
  rw [UInt64.toNat_div] at share difference
  have rise : slashedBalanceSum b - slashedBalanceSum a = run.validator.effectiveBalance.toNat := by
    omega
  refine ⟨by omega, ?_⟩
  rw [rise, finalPotential]
  have := lowered.2.2.2
  have := raised.2.2.2
  have := last.2.2.2
  omega

/-- A slashing at the epoch of a block keeps that epoch, under the bound on the potential. -/
theorem slashValidator_potentialRise {a b : BeaconState preset fork} {i : ValidatorIndex}
    {whistleblower : Option ValidatorIndex} {validator : Validator} {epoch : Nat}
    (found : getValidator a i = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch a) = true)
    (ok : slashValidator config a i whistleblower = .ok b) :
    PotentialRiseOn (fun s => (getCurrentEpoch s).toNat = epoch) epoch 0 a b := by
  intro current
  have slot := (frame_slashValidator ok).toBlockFrame.slot
  refine ⟨by rw [← current]; simp only [getCurrentEpoch, slot], ?_⟩
  simpa using slashValidator_potential current found slashable ok

/-- A step that holds at the epoch of a block, and keeps the facts of a block, holds with them. -/
theorem PotentialRise.of_epoch {epoch amount : Nat} {a b : BeaconState preset fork}
    (rise : PotentialRiseOn (fun s => (getCurrentEpoch s).toNat = epoch) epoch amount a b)
    (shape : PotentialShape epoch a → PotentialShape epoch b) : PotentialRise epoch amount a b :=
  fun held => ⟨shape held, (rise held.current).2⟩

/-- A proposer slashing moves the share of its proposer to the slashed balances. -/
theorem potentialRise_proposerSlashing {epoch : Nat} {a b : BeaconState preset fork}
    {slashing : ProposerSlashing _}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processProposerSlashing config checks a slashing = .ok b) :
    PotentialRise epoch 0 a b := by
  refine PotentialRise.of_epoch ?_ (PotentialShape.of_capStep
    (frame_processProposerSlashing ok).toFrame (CapStep.proposerSlashing ok).1 delay)
  obtain ⟨run, rfl⟩ := processProposerSlashing_steps ok
  exact slashValidator_potentialRise run.proposerOk run.slashable run.nextOk

/-- An attester slashing moves the shares of the validators it slashes to the slashed balances. -/
theorem potentialRise_attesterSlashing {epoch : Nat} {a b : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processAttesterSlashing config checks a slashing = .ok b) :
    PotentialRise epoch 0 a b := by
  refine PotentialRise.of_epoch ?_ (PotentialShape.of_capStep
    (frame_processAttesterSlashing ok).toFrame (CapStep.attesterSlashing ok).1 delay)
  exact foldlM_slashIfSlashable_rel (PotentialRiseOn _ epoch 0) (PotentialRiseOn.refl epoch)
    (fun one two => by simpa using one.trans two)
    (fun found slashable slashed => slashValidator_potentialRise found slashable slashed)
    (foldlM_slashIfSlashable_of_processAttesterSlashing ok)

/-- A step that keeps the caps keeps the facts, and with the slashings it rises by the bound. -/
theorem PotentialRise.of_capStep {epoch amount : Nat} {a b : BeaconState preset fork}
    (frame : Frame a b) (cap : CapStep config a b)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (slashings : b.slashings = a.slashings)
    (le : PotentialShape epoch a → supplyPotential b epoch ≤ supplyPotential a epoch + amount) :
    PotentialRise epoch amount a b :=
  PotentialRiseOn.of_le slashings fun shape =>
    ⟨PotentialShape.of_capStep frame cap delay shape, le shape⟩

/-! ## Exits and credentials -/

/-- An exit keeps the facts of a block and does not raise the potential. -/
theorem potentialRise_exit {epoch : Nat} {s t : BeaconState preset fork} {i : ValidatorIndex}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : initiateValidatorExit config s i = .ok t) : PotentialRise epoch 0 s t :=
  PotentialRise.of_capStep (frame_initiateValidatorExit ok).toBlockFrame.toFrame
    (CapStep.exit ok).1 delay (initiateValidatorExit_facts ok epoch).2.1
    fun _ => (initiateValidatorExit_facts ok epoch).2.2.2.2.2.2

/-- A voluntary exit keeps the facts of a block and does not raise the potential. -/
theorem potentialRise_voluntaryExit {epoch : Nat} {s t : BeaconState preset fork}
    {signed : SignedVoluntaryExit}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processVoluntaryExit config checks s signed = .ok t) : PotentialRise epoch 0 s t :=
  potentialRise_exit delay (processVoluntaryExit_initiates ok)

/-- A change of credentials keeps the facts of a block and every share. -/
theorem potentialRise_blsChange {epoch : Nat} {s t : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    PotentialRise epoch 0 s t := by
  refine PotentialRise.of_capStep (frame_processBlsToExecutionChange ok).toFrame
    (CapStep.blsChange ok).1 delay ?_ fun _ => ?_
  · obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
    obtain ⟨_, next⟩ := setValidator_ok run.nextOk
    show run.next.slashings = _
    rw [next]
    rfl
  · obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
    obtain ⟨inside, next⟩ := setValidator_ok run.nextOk
    obtain ⟨_, stored⟩ :=
      Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp run.validatorOk)
    show supplyPotential run.next epoch ≤ _
    rw [next]
    refine (supplyPotential_putValidator _ inside _ epoch fun balance => ?_).trans
      (Nat.le_add_right _ _)
    rw [stored]
    apply Nat.le_of_eq
    apply potentialShare_congr <;> rfl

/-! ## Requests -/

/-- The potential reads only the registry, the balances, the slashings and the pending deposits. -/
theorem supplyPotential_congr {a b : BeaconState preset fork}
    (validators : b.validators = a.validators) (balances : b.balances = a.balances)
    (slashings : b.slashings = a.slashings) (pending : b.pendingDeposits = a.pendingDeposits)
    (epoch : Nat) : supplyPotential b epoch = supplyPotential a epoch := by
  unfold supplyPotential slashedBalanceSum pendingDepositSum
  rw [validators, balances, slashings, pending]

/-- A deposit request adds its amount to the pending deposits, and keeps the registry. -/
theorem potentialRise_depositRequest {epoch : Nat} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) :
    PotentialRise epoch request.amount.toNat s t := by
  obtain ⟨added, -, balances, start, records, pending, shape⟩ := processDepositRequest_ok ok
  have validators : t.validators = s.validators := by rw [shape]
  have slashings : t.slashings = s.slashings := by rw [shape]
  refine PotentialRiseOn.of_le slashings fun held =>
    ⟨held.of_frame (frame_processDepositRequest ok).toFrame validators, ?_⟩
  have sameShares : potentialShareAt t epoch = potentialShareAt s epoch := by
    unfold potentialShareAt
    rw [validators, balances]
  have sameSlashed := slashedBalanceSum_eq_of_slashings slashings
  rcases added with pushed | ⟨-, kept⟩
  · rw [supplyPotential_eq, supplyPotential_eq, pendingDepositSum_of_push electra pushed]
    rw [sameShares, sameSlashed, validators]
    dsimp only
    omega
  -- From PQ a deposit that its preregistration rejects keeps the queue.
  · rw [supplyPotential_congr validators balances slashings kept]
    exact Nat.le_add_right _ _

/-- A partial withdrawal only joins its queue, so it keeps the potential. -/
theorem requestPartialWithdrawal_potential {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {validator : Validator}
    {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index validator amount owed = .ok t)
    (epoch : Nat) :
    t.slashings = s.slashings ∧ supplyPotential t epoch = supplyPotential s epoch := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := ok
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact ⟨rfl, rfl⟩
  · cases ok
    exact ⟨rfl, rfl⟩

/-- A withdrawal request starts an exit, queues a partial withdrawal, or does nothing. -/
theorem withdrawalRequest_potential {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) (epoch : Nat) :
    t.slashings = s.slashings ∧ supplyPotential t epoch ≤ supplyPotential s epoch := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact ⟨rfl, Nat.le_refl _⟩
  · have facts := initiateValidatorExit_facts exited epoch
    exact ⟨facts.2.1, facts.2.2.2.2.2.2⟩
  · have facts := requestPartialWithdrawal_potential withdrawn epoch
    exact ⟨facts.1, Nat.le_of_eq facts.2⟩

/-- A withdrawal request keeps the facts of a block and does not raise the potential. -/
theorem potentialRise_withdrawalRequest {epoch : Nat} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    PotentialRise epoch 0 s t :=
  PotentialRise.of_capStep (frame_processWithdrawalRequest ok).toFrame
    (CapStep.withdrawalRequest ok).1 delay (withdrawalRequest_potential ok epoch).1
    fun _ => (withdrawalRequest_potential ok epoch).2

/-- From PQ, a voluntary exit request keeps the facts of a block and does not raise the potential.
-/
theorem potentialRise_voluntaryExitRequest {epoch : Nat} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processVoluntaryExitRequest config s pq request = .ok t) :
    PotentialRise epoch 0 s t := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · exact PotentialRiseOn.refl epoch _
  · exact potentialRise_exit delay exited

/-- Credentials with an address are not compounding. -/
private theorem not_compounding_of_eth1 {validator : Validator}
    (eth1 : hasEth1WithdrawalCredential validator = true) :
    hasCompoundingWithdrawalCredential validator = false := by
  simp only [hasEth1WithdrawalCredential, beq_iff_eq] at eth1
  simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, eth1]
  decide

/-- A queued consolidation starts the exit of its source, so it does not raise the potential. -/
theorem queueConsolidation_potential {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (stays : source.exitEpoch = FAR_FUTURE_EPOCH)
    (at_source : s.validators.data[sourceIndex.toNat]? = some source)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t)
    (epoch : Nat) :
    t.slashings = s.slashings ∧ supplyPotential t epoch ≤ supplyPotential s epoch := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  have churnState : run.churn.result.1.validators = s.validators := rfl
  have stored : run.churn.result.1.validators.data[sourceIndex.toNat] = source := by
    rw [Array.getElem?_eq_getElem inside] at at_source
    exact Option.some.inj at_source
  refine ⟨by show run.written.slashings = _; rw [written]; rfl, ?_⟩
  show supplyPotential run.written epoch ≤ _
  rw [written]
  refine (supplyPotential_putValidator _ inside _ epoch fun balance => ?_).trans (Nat.le_of_eq rfl)
  rw [stored]
  apply potentialShare_le_of_far stays <;> rfl

/-- A switch to compounding credentials of a validator without an exit keeps the potential down.

The excess of its balance over the least balance to activate moves to the pending deposits.

Its effective balance is at most that least balance, so its share falls by the excess at least.
-/
theorem switchToCompounding_potential {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator}
    (found : s.validators.data[index.toNat]? = some validator)
    (unslashed : validator.slashed = false) (far : validator.exitEpoch = FAR_FUTURE_EPOCH)
    (small : validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat)
    (ok : switchToCompoundingValidator s electra index = .ok t) (epoch : Nat) :
    t.slashings = s.slashings ∧ supplyPotential t epoch ≤ supplyPotential s epoch := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  obtain ⟨inside, stored⟩ :=
    Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp run.validatorOk)
  have same : run.validator = validator := by
    rw [Array.getElem?_eq_getElem inside, stored] at found
    exact Option.some.inj found
  subst same
  obtain ⟨switchedInside, switched⟩ := setValidator_ok run.switchedOk
  obtain ⟨queue, queued⟩ := queueExcessActiveBalance_steps run.queuedOk
  -- The queueing writes only the balances and the pending deposits.
  have validators : queue.result.validators = run.switched.validators := by
    rw [queue.result_writes]
  have slashings : queue.result.slashings = run.switched.slashings := by
    rw [queue.result_writes]
  have switchedSlashings : run.switched.slashings = s.slashings := by
    rw [switched]
    rfl
  show run.queued.slashings = s.slashings ∧ supplyPotential run.queued epoch ≤ _
  rw [queued, slashings, switchedSlashings]
  refine ⟨rfl, ?_⟩
  -- The new record has the flag, the exit and the stake of the old one.
  let switchedRecord : Validator := { run.validator with
    withdrawalCredentials :=
      run.validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] }
  have read : run.switched.validators.data[index.toNat]? = some switchedRecord := by
    rw [switched]
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    exact Array.getElem?_set_self switchedInside
  have readOthers (j : Nat) (apart : j ≠ index.toNat) :
      run.switched.validators.data[j]? = s.validators.data[j]? := by
    rw [switched]
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    exact Array.getElem?_set_ne switchedInside (Ne.symm apart)
  have switchedSize : run.switched.validators.data.size = s.validators.data.size := by
    rw [switched]
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  have switchedBalances : run.switched.balances = s.balances := by
    rw [switched]
    rfl
  have switchedPending : run.switched.pendingDeposits = s.pendingDeposits := by
    rw [switched]
    rfl
  have balanceRead : s.balances.data[index.toNat]? = some queue.balance := by
    rw [← switchedBalances]
    exact getBalance_eq_ok_iff.mp queue.balanceOk
  -- The share of the validator before is the larger of its balance and its stake.
  have before : potentialShareAt s epoch index.toNat =
      max queue.balance.toNat run.validator.effectiveBalance.toNat := by
    unfold potentialShareAt potentialShare
    simp [found, balanceRead, unslashed, far]
  by_cases above : preset.MIN_ACTIVATION_BALANCE < queue.balance
  · have pushed := appendWithinLimit_data (queue.pendingOk above)
    have pending := pendingDepositSum_of_push (s := run.switched) (t := queue.result) electra (by
      rw [queue.pendingDeposits_result, ite_eq_left above, pushed])
    have excess := UInt64.lt_iff_toNat_lt.mp above
    simp only [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)] at pending
    rw [supplyPotential_eq, supplyPotential_eq, pending]
    have sameSlashed := slashedBalanceSum_eq_of_slashings (slashings.trans switchedSlashings)
    have samePending : pendingDepositSum run.switched = pendingDepositSum s := by
      unfold pendingDepositSum
      rw [switchedPending]
    have shares := shares_le_of_one (a := s) (b := queue.result) (epoch := epoch)
      (i := index.toNat) (c := queue.balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) (d := 0)
      (by rw [validators, switchedSize])
      (fun j apart => by
        unfold potentialShareAt
        rw [validators, readOthers j apart, queue.getElem?_balances_result, ite_eq_right apart,
          switchedBalances])
      (by
        rw [before]
        unfold potentialShareAt
        rw [validators, read, queue.getElem?_balances_result, ite_eq_left rfl]
        simp only [Option.map_some, Option.getD_some, potentialShare, switchedRecord, unslashed,
          far, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
        have low : (min queue.balance preset.MIN_ACTIVATION_BALANCE).toNat =
            preset.MIN_ACTIVATION_BALANCE.toNat := by
          rw [UInt64.min_def, ite_eq_right_iff.mpr fun le => absurd above (UInt64.not_lt.mpr le)]
        rw [low]
        omega)
      (.inl (by
        have := (Array.getElem?_eq_some_iff.mp found).1
        exact this))
    omega
  · rw [queue.result_of_not_lt above]
    rw [switched]
    refine supplyPotential_putValidator _ switchedInside _ epoch fun balance => ?_
    rw [stored]
    apply Nat.le_of_eq
    apply potentialShare_congr <;> rfl

/-- A consolidation request switches credentials, queues a consolidation, or does nothing.

None of them raises the potential, from a state with the facts of a block. -/
theorem consolidationRequest_potential {epoch : Nat} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest} (shape : PotentialShape epoch s)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    t.slashings = s.slashings ∧ supplyPotential t epoch ≤ supplyPotential s epoch := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, validator, accepted, switched⟩ |
    ⟨_, source, _, _, accepted, queued⟩
  · exact ⟨rfl, Nat.le_refl _⟩
  · have valid := accepted.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at valid
    obtain ⟨⟨⟨-, eth1⟩, -⟩, far⟩ := valid
    have member := Array.mem_of_getElem? accepted.found
    -- A slashed validator has an exit, so this one is not slashed.
    have unslashed : validator.slashed = false := by
      cases flag : validator.slashed
      · rfl
      · exact absurd far (shape.exiting _ validator accepted.found flag)
    -- From Electra, credentials with an address cap the stake at the least balance to activate.
    have small : validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat := by
      have bound := shape.capped validator member
      simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte, getMaxEffectiveBalance,
        not_compounding_of_eth1 eth1, Bool.false_eq_true] at bound
      exact UInt64.le_iff_toNat_le.mp bound
    exact switchToCompounding_potential accepted.found unslashed far small switched epoch
  · exact queueConsolidation_potential accepted.sourceStays accepted.sourceAt queued epoch

/-- A consolidation request keeps the facts of a block and does not raise the potential. -/
theorem potentialRise_consolidationRequest {epoch : Nat} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest} (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    PotentialRise epoch 0 s t := by
  intro shape
  obtain ⟨slashings, le⟩ := consolidationRequest_potential shape ok
  exact PotentialRiseOn.of_le (P := PotentialShape epoch) slashings
    (fun held => ⟨PotentialShape.of_capStep (frame_processConsolidationRequest ok).toFrame
      (CapStep.consolidationRequest caps.compounding ok).1 delay held, le⟩) shape

/-! ## The steps before the operations -/

/-- Withdrawals lower balances, and keep the facts of a block. -/
theorem potentialRise_withdrawals {epoch : Nat} {s t : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals s capella payload = .ok t) : PotentialRise epoch 0 s t := by
  have withdraw {a b : BeaconState preset fork} {w : Withdrawal}
      (applied : applyWithdrawal a w = .ok b) : PotentialRise epoch 0 a b := by
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases applied
    · exact PotentialRise.of_same rfl rfl rfl rfl rfl
    · exact potentialRise_decreaseBalance lowered
  have expected {a b : BeaconState preset fork} {expected : ExpectedWithdrawals}
      (applied : applyExpectedWithdrawals a capella expected = .ok b) :
      PotentialRise epoch 0 a b := by
    apply applyExpectedWithdrawals_of_setters (PotentialRise epoch 0)
      (fun a => PotentialRiseOn.refl epoch a) (fun one two => by simpa using one.trans two)
      withdraw _ _ _ _ _ _ applied
    all_goals exact fun _ _ => PotentialRise.of_same rfl rfl rfl rfl rfl
  exact processWithdrawals_of (PotentialRise epoch 0) (PotentialRiseOn.refl epoch _)
    (fun _ => expected) ok

/-- The execution part of a block does not raise the potential. -/
theorem potentialRise_blockExecution {epoch : Nat} {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    PotentialRise epoch 0 s t :=
  processBlockExecution_of_writes (PotentialRise epoch 0) (PotentialRiseOn.refl epoch _)
    (fun one two => by simpa using one.trans two) potentialRise_withdrawals
    (fun _ _ => PotentialRise.of_same rfl rfl rfl rfl rfl) ok

/-- The payload of the parent brings the amounts of its deposit requests. -/
theorem potentialRise_parentPayload {epoch : Nat} {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    PotentialRise epoch (((body.parentExecutionRequests gloas).deposits.data.toList.map
      (·.amount.toNat)).sum) s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations,
      validatorRecords, builderRecords, _, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, -, requestedOk, -, rfl⟩
  · exact (PotentialRiseOn.refl epoch _).mono (Nat.zero_le _)
  have settle : PotentialRise epoch 0 s settled := by
    rw [settleParentPayment_eq settledOk]
    exact PotentialRise.of_same rfl rfl rfl rfl rfl
  have deposits := PotentialRiseOn.foldlM
    (amount := fun request : DepositRequest => request.amount.toNat)
    (fun _ _ _ ok => potentialRise_depositRequest (epoch := epoch) ok) depositsOk
  have withdrawals := PotentialRiseOn.foldlM_zero
    (fun _ _ _ ok => potentialRise_withdrawalRequest (epoch := epoch) delay ok) withdrawalsOk
  have consolidations := PotentialRiseOn.foldlM_zero
    (fun _ _ _ ok => potentialRise_consolidationRequest (epoch := epoch) caps delay ok)
    consolidationsOk
  have builders := PotentialRiseOn.foldlM_zero (P := PotentialShape epoch) (epoch := epoch)
    (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_eq ok
      exact PotentialRise.of_same rfl rfl rfl rfl rfl) buildersOk
  have exits := PotentialRiseOn.foldlM_zero (P := PotentialShape epoch) (epoch := epoch)
    (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact PotentialRise.of_same rfl rfl rfl rfl rfl) exitsOk
  -- From PQ the voluntary exits of validators follow the PQ registrations and preregistrations.
  have registered : PotentialRise epoch 0 exited { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations
      validatorPreregistrations := validatorRecords
      builderPreregistrations := builderRecords } :=
    PotentialRise.of_same rfl rfl rfl rfl rfl
  have voluntary := processParentVoluntaryExits_rel (PotentialRise epoch 0)
    (PotentialRiseOn.refl epoch) (fun one two => (one.trans two).mono (by simp))
    (potentialRise_voluntaryExitRequest delay) requestedOk
  have whole := (settle.trans deposits).trans <| withdrawals.trans <| consolidations.trans <|
    builders.trans <| exits.trans <| registered.trans voluntary
  refine (whole.trans (PotentialRise.of_same (epoch := epoch) ?_ ?_ ?_ ?_ ?_)).mono (by simp)
  all_goals rfl

/-- The header of a block does not move the potential. -/
theorem potentialRise_header {epoch : Nat} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork} (ok : processBlockHeader s block = .ok t) :
    PotentialRise epoch 0 s t := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
  exact PotentialRise.of_same rfl rfl rfl rfl rfl

/-- The randao reveal of a block does not move the potential. -/
theorem potentialRise_randao {epoch : Nat} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} (ok : processRandao config checks s body = .ok t) :
    PotentialRise epoch 0 s t := by
  obtain ⟨_, rfl⟩ := processRandao_eq ok
  exact PotentialRise.of_same rfl rfl rfl rfl rfl

/-- The vote on the deposit contract of a block does not move the potential. -/
theorem potentialRise_eth1 {epoch : Nat} {s t : BeaconState preset fork}
    {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    (ok : processEth1Data before s body = .ok t) : PotentialRise epoch 0 s t := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
  exact PotentialRise.of_same (by rw [← rest]) (by rw [← rest]) (by rw [← rest]) (by rw [← rest])
    (by rw [← rest])

/-! ## Deposits -/

/-- A new validator joins at the end of the registry, with its amount as the balance there.

Its effective balance is at most that amount, so the potential rises by at most the amount. -/
theorem addValidatorToRegistry_potential {s t : BeaconState preset fork}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (matched : BalancesMatch s)
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s key credentials amount extras = .ok t)
    (epoch : Nat) :
    t.slashings = s.slashings ∧ t.pendingDeposits = s.pendingDeposits ∧
      supplyPotential t epoch ≤ supplyPotential s epoch + amount.toNat := by
  have slashings : t.slashings = s.slashings := by
    unfold addValidatorToRegistry at ok
    split at ok
    · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
      rfl
    · split at ok
      · cases ok
        rfl
      · cases ok
  -- The balance at the new position is the amount.
  have fresh : t.balances.data[s.validators.data.size]? = some amount := by
    unfold addValidatorToRegistry at ok
    split at ok
    · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at ok
      obtain ⟨index, indexOk, _, _, _, balancesOk, _, _, _, _, _, _, rfl⟩ := ok
      have atEnd := (getIndexForNewValidator_ok_iff.mp indexOk).2
      show _ = _
      rw [setOrAppendList_getElem? balancesOk, ite_eq_left atEnd.symm]
    · split at ok
      · cases ok
        show (s.balances.data.push amount)[s.validators.data.size]? = some amount
        unfold BalancesMatch at matched
        rw [← matched, Array.getElem?_push_size]
      · cases ok
  have pushed := addValidatorToRegistry_validators_eq_push ok
  refine ⟨slashings, addValidatorToRegistry_pendingDeposits ok, ?_⟩
  rw [supplyPotential_eq, supplyPotential_eq, pushed, Array.size_push, List.range_succ,
    List.map_append, List.sum_append]
  have sameSlashed := slashedBalanceSum_eq_of_slashings slashings
  have samePending : pendingDepositSum t = pendingDepositSum s := by
    unfold pendingDepositSum
    rw [addValidatorToRegistry_pendingDeposits ok]
  -- The earlier positions keep their validators and their balances.
  have earlier : ((List.range s.validators.data.size).map (potentialShareAt t epoch)) =
      ((List.range s.validators.data.size).map (potentialShareAt s epoch)) := by
    refine List.map_congr_left fun j member => ?_
    have below := List.mem_range.mp member
    unfold potentialShareAt
    rw [pushed, Array.getElem?_push_lt below]
    cases read : s.balances.data[j]? with
    | none =>
      have outside : s.balances.data.size ≤ j := Array.getElem?_eq_none_iff.mp read
      unfold BalancesMatch at matched
      omega
    | some balance =>
      rw [addValidatorToRegistry_balance ok below read, Array.getElem?_eq_getElem below]
  -- The new share is at most the amount.
  have last : potentialShareAt t epoch s.validators.data.size ≤ amount.toNat := by
    unfold potentialShareAt potentialShare
    rw [pushed, Array.getElem?_push_size, fresh]
    have effective := UInt64.le_iff_toNat_le.mp
      (getValidatorFromDeposit_effectiveBalance_le (preset := preset) (fork := fork)
        (extras := extras) key credentials amount)
    simp only [Option.map_some, Option.getD_some]
    split
    · exact Nat.zero_le _
    · split <;> omega
  rw [earlier, sameSlashed, samePending]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- A deposit of a block raises the potential by at most its amount, from a matched state. -/
theorem applyDeposit_potential {s t : BeaconState preset fork}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature} (matched : BalancesMatch s)
    (ok : applyDeposit config checks s key credentials amount signature = .ok t) (epoch : Nat) :
    t.slashings = s.slashings ∧
      supplyPotential t epoch ≤ supplyPotential s epoch + amount.toNat := by
  rcases applyDeposit_cases ok with rfl | ⟨electra, middle, pending, added, pushed, rfl⟩ |
    ⟨-, applied⟩
  · exact ⟨rfl, Nat.le_add_right _ _⟩
  · -- From Electra a new validator starts at zero, and the amount waits in the queue.
    have first : middle.slashings = s.slashings ∧
        supplyPotential middle epoch ≤ supplyPotential s epoch := by
      rcases added with rfl | ⟨-, addedOk⟩
      · exact ⟨rfl, Nat.le_refl _⟩
      · obtain ⟨slashings, -, bound⟩ := addValidatorToRegistry_potential matched addedOk epoch
        exact ⟨slashings, by simpa using bound⟩
    refine ⟨first.1, ?_⟩
    have queued := pendingDepositSum_of_push (s := middle)
      (t := { middle with pendingDeposits := fun _ => pending }) electra pushed
    have same : supplyPotential { middle with pendingDeposits := fun _ => pending } epoch =
        supplyPotential middle epoch + amount.toNat := by
      rw [supplyPotential_eq, supplyPotential_eq, queued]
      have shares : ((List.range middle.validators.data.size).map (potentialShareAt
          { middle with pendingDeposits := fun _ => pending } epoch)).sum =
          ((List.range middle.validators.data.size).map (potentialShareAt middle epoch)).sum :=
        rfl
      have slashed : slashedBalanceSum { middle with pendingDeposits := fun _ => pending } =
          slashedBalanceSum middle := rfl
      dsimp only at shares slashed ⊢
      omega
    have := first.2
    omega
  · -- Before Electra the amount joins a balance, or a new validator.
    rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ | ⟨-, addedOk⟩
    · exact ⟨rfl, Nat.le_add_right _ _⟩
    · obtain ⟨-, slashings, -, bound⟩ := increaseBalance_potential raised epoch
      exact ⟨slashings, bound⟩
    · obtain ⟨slashings, -, bound⟩ := addValidatorToRegistry_potential matched addedOk epoch
      exact ⟨slashings, bound⟩

/-- A deposit of a block keeps the facts of a block and raises the potential by its amount. -/
theorem potentialRise_deposit {epoch : Nat} {s t : BeaconState preset fork}
    {before : fork < .hegota} {deposit : Deposit}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processDeposit config checks before s deposit = .ok t) :
    PotentialRise epoch deposit.data.amount.toNat s t := by
  obtain ⟨-, -, next, -, applied⟩ := processDeposit_ok ok
  have facts (matched : BalancesMatch s) := applyDeposit_potential (s := { s with
    eth1DepositIndex := fun _ => next }) matched applied epoch
  intro shape
  obtain ⟨slashings, bound⟩ := facts shape.matched
  exact PotentialRiseOn.of_le (P := PotentialShape epoch) slashings
    (fun held => ⟨PotentialShape.of_capStep (frame_processDeposit ok).toFrame
      (CapStep.processDeposit ok).1 delay held, bound⟩) shape

/-! ## The sync aggregate -/

/-- The sync aggregate raises the potential by at most its bound on the rewards.

Each seat pays at most the participant reward to its member and a share to the proposer. -/
theorem potentialRise_syncAggregate {epoch : Nat} {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {last after : BeaconState preset fork}
    (computed : processSyncAggregate config checks last altair aggregate = .ok after) :
    PotentialRise epoch (syncRewardCap preset last) last after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have shareOk := run.proposerRewardOk
  simp only [syncProposerReward, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at shareOk
  obtain ⟨scaled, scaledOk, proposerRewardOk⟩ := shareOk
  rw [Uint64.mulChecked_ok_iff] at scaledOk
  rw [Uint64.divChecked_ok_iff] at proposerRewardOk
  obtain ⟨total, perIncrement, totalOk, perIncrementOk, -, rewardValue⟩ :=
    syncParticipantReward_ok run.rewardOk
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  -- Each member pays at most the reward to itself and the share to the proposer.
  have each : ∀ (a : BeaconState preset fork) member b,
      applySyncReward run.reward run.proposerReward (getBeaconProposerIndex last) a member =
        .ok b →
        PotentialRise epoch (run.reward.toNat + run.proposerReward.toNat) a b := by
    intro a member b ok
    cases signed : member.2
    · exact (potentialRise_decreaseBalance
        ((applySyncReward_ok_iff_of_unsigned signed).mp ok)).mono (Nat.zero_le _)
    · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
      unfold SignedSyncRewardRun.result
      exact (potentialRise_increaseBalance step.raisedOk).trans
        (potentialRise_increaseBalance step.paidOk)
  have whole := PotentialRiseOn.foldlM
    (amount := fun _ => run.reward.toNat + run.proposerReward.toNat) each folded
  refine whole.mono ?_
  -- The members are the keys of the committee, one for each of its seats.
  have onList : (last.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
      (validatorIndexOfPubkey last) = .ok run.members.toList := by
    rw [← Array.toList_mapM, run.membersOk]
    rfl
  have length := mapM_ok_length onList
  have seats : (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList.length ≤
      preset.SYNC_COMMITTEE_SIZE.toNat := by
    simp only [Array.toList_zip, List.length_zip, Array.length_toList] at length ⊢
    simp only [Vector.size_toArray] at length
    omega
  have cap : syncRewardCap preset last = preset.SYNC_COMMITTEE_SIZE.toNat *
      (run.reward.toNat + run.proposerReward.toNat) := by
    have participant : run.reward.toNat = total.toNat /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat *
          SYNC_REWARD_WEIGHT.toNat / WEIGHT_DENOMINATOR.toNat / preset.SLOTS_PER_EPOCH.toNat /
            preset.SYNC_COMMITTEE_SIZE.toNat := by
      rw [rewardValue, Nat.mul_comm perIncrement.toNat]
    simp only [syncRewardCap, altair, ↓reduceIte, totalOk, perIncrementOk]
    rw [proposerRewardOk.2, scaledOk.2, participant]
    rfl
  simp only [List.map_const', List.sum_replicate, cap]
  exact Nat.mul_le_mul_right _ seats

/-! ## Attestations -/

/-- An attestation keeps the registry, and raises the potential by at most the rise of the balances.

From Altair it raises one balance, that of the proposer, and before Altair none. -/
theorem attestation_potential {s t : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (ok : processAttestation config checks s parentSlot attestation = .ok t) (epoch : Nat) :
    t.validators = s.validators ∧ t.slashings = s.slashings ∧
      t.pendingDeposits = s.pendingDeposits ∧
      supplyPotential t epoch + balanceSum s ≤ supplyPotential s epoch + balanceSum t := by
  by_cases altair : .altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    -- Writing the flags keeps the potential and the balances.
    have flags : (setEpochParticipation s (attestation.data.target.epoch == getCurrentEpoch s)
        run.updated).validators = s.validators ∧
        (setEpochParticipation s (attestation.data.target.epoch == getCurrentEpoch s)
          run.updated).balances = s.balances ∧
        (setEpochParticipation s (attestation.data.target.epoch == getCurrentEpoch s)
          run.updated).slashings = s.slashings ∧
        (setEpochParticipation s (attestation.data.target.epoch == getCurrentEpoch s)
          run.updated).pendingDeposits = s.pendingDeposits := by
      unfold setEpochParticipation
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨validators, slashings, pending, bound⟩ := increaseBalance_potential run.raisedOk epoch
    have summed := balanceSum_increaseBalance run.raisedOk
    have start := supplyPotential_congr flags.1 flags.2.1 flags.2.2.1 flags.2.2.2 epoch
    have startSum : balanceSum (setEpochParticipation s
        (attestation.data.target.epoch == getCurrentEpoch s) run.updated) = balanceSum s := by
      unfold balanceSum
      rw [flags.2.1]
    -- Weighing a payment from Gloas changes only the pending payments of builders.
    have last : run.result.validators = run.raised.validators ∧
        run.result.balances = run.raised.balances ∧ run.result.slashings = run.raised.slashings ∧
        run.result.pendingDeposits = run.raised.pendingDeposits := by
      rw [run.result_writes]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have lastSum : balanceSum run.result = balanceSum run.raised := by
      unfold balanceSum
      rw [last.2.1]
    refine ⟨by rw [last.1, validators, flags.1], by rw [last.2.2.1, slashings, flags.2.2.1],
      by rw [last.2.2.2, pending, flags.2.2.2], ?_⟩
    rw [supplyPotential_congr last.1 last.2.1 last.2.2.1 last.2.2.2 epoch, lastSum]
    omega
  · obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept := recordPendingAttestation_ok recorded
    have fields : t.validators = s.validators ∧ t.balances = s.balances ∧
        t.slashings = s.slashings ∧ t.pendingDeposits = s.pendingDeposits := by
      split at kept
      all_goals
        obtain ⟨_, rest⟩ := kept
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← rest]
    have sums : balanceSum t = balanceSum s := by
      unfold balanceSum
      rw [fields.2.1]
    refine ⟨fields.1, fields.2.2.1, fields.2.2.2, ?_⟩
    rw [supplyPotential_congr fields.1 fields.2.1 fields.2.2.1 fields.2.2.2 epoch, sums]

/-- The attestations of a block keep the registry, the slashings and the pending deposits.

They raise the potential by at most the rise of the balances. -/
theorem attestations_potential {s t : BeaconState preset fork} {parentSlot : Slot}
    {attestations : List (Attestation preset fork)}
    (ok : attestations.foldlM (processAttestation config checks · parentSlot ·) s = .ok t)
    (epoch : Nat) :
    t.validators = s.validators ∧ t.slashings = s.slashings ∧
      t.pendingDeposits = s.pendingDeposits ∧
      supplyPotential t epoch + balanceSum s ≤ supplyPotential s epoch + balanceSum t :=
  foldlM_ok_rel (fun a b : BeaconState preset fork => b.validators = a.validators ∧
      b.slashings = a.slashings ∧ b.pendingDeposits = a.pendingDeposits ∧
      supplyPotential b epoch + balanceSum a ≤ supplyPotential a epoch + balanceSum b)
    (fun _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      by have := one.2.2.2; have := two.2.2.2; omega⟩)
    (fun _ _ _ step => attestation_potential step epoch) ok

end EthLib.Consensus
