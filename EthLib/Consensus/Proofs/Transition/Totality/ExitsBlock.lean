module

public import EthLib.Consensus.Proofs.Transition.Totality.EpochExits
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
public import EthLib.Consensus.Transition.StateTransition
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import Batteries.Data.UInt

/-!
# Proofs: the exit queue after one block

A block moves the exit and consolidation queues through exits, slashings and two kinds of request.

Each validator that starts to exit moves the end of its queue by at most its cost.

That cost is its effective balance in increments, plus one.

The validator then stops owing it.

So the end of each queue, plus the cost still owed, rises only through two kinds of steps:

- A new validator owes its cost from the moment it joins.
- A partial withdrawal moves the exit queue with no exit.

Such a withdrawal moves the queue by at most its amount in increments, plus one.

That amount is capped by the balance of the validator.

Before Electra an exit moves the latest exit epoch by at most one, which is within its cost.

From Electra, the churn carried for exits stays within one churn bound or its value before.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The withdrawal requests that a block body carries, from Electra.

Before Gloas they come with the payload of the block, and from Gloas with that of its parent. -/
def blockWithdrawalRequests (body : BeaconBlockBody preset fork) : List WithdrawalRequest :=
  if gloas : .glamsterdam ≤ fork then (body.parentExecutionRequests gloas).withdrawals.data.toList
  else if electra : .pectra ≤ fork then
    (body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).withdrawals.data.toList
  else []

/-- A bound on the epochs by which the withdrawal requests of a block move the exit queue.

A partial withdrawal takes at most its requested amount and at most the balance of its validator.

Each withdrawal request counts the smaller of its amount and a cap, in increments, plus one.

The cap stands for a bound on the balance of the validator. -/
def partialExitCost (preset : Preset) (cap : Nat) (body : BeaconBlockBody preset fork) : Nat :=
  ((blockWithdrawalRequests body).map fun request =>
    min request.amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1).sum

/-- The cost in the exit queue of the validators from a position on, whether they exit or not.

Each one counts its effective balance in increments, plus one. -/
def exitCostFrom (preset : Preset) (state : BeaconState preset fork) (count : Nat) : Nat :=
  ((state.validators.data.toList.drop count).map fun validator =>
    validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1).sum

/-! ## The costs, read through the exit epochs and the effective balances -/

section Costs

/-- The exit epoch and the effective balance of each validator, in registry order. -/
private def keys (s : BeaconState preset fork) : List (Epoch × Gwei) :=
  s.validators.data.toList.map fun v => (v.exitEpoch, v.effectiveBalance)

/-- The cost of a validator: its effective balance in increments, plus one. -/
private def costK (preset : Preset) (k : Epoch × Gwei) : Nat :=
  k.2.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1

/-- The cost a validator still owes: its cost if it has not started to exit, and zero otherwise. -/
private def owedK (preset : Preset) (k : Epoch × Gwei) : Nat :=
  if k.1 = FAR_FUTURE_EPOCH then costK preset k else 0

private theorem length_keys (s : BeaconState preset fork) :
    (keys s).length = s.validators.data.size := by
  simp [keys]

private theorem exitCost_keys (s : BeaconState preset fork) :
    exitCost preset s = ((keys s).map (owedK preset)).sum := by
  unfold exitCost keys
  generalize s.validators.data.toList = l
  induction l with
  | nil => rfl
  | cons v rest ih =>
    by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH <;>
      simp [far, owedK, costK, ih]

private theorem exitCostFrom_keys (s : BeaconState preset fork) (n : Nat) :
    exitCostFrom preset s n = (((keys s).map (costK preset)).drop n).sum := by
  simp [exitCostFrom, keys, costK, List.map_drop, List.map_map, Function.comp_def]

private theorem effectiveBalanceSum_keys (s : BeaconState preset fork) :
    effectiveBalanceSum s = ((keys s).map (·.2.toNat)).sum := by
  simp [effectiveBalanceSum, keys, List.map_map, Function.comp_def]

private theorem keys_putValidator (s : BeaconState preset fork) {i : Nat}
    (inside : i < s.validators.data.size) (v : Validator) :
    keys (s.putValidator i inside v) = (keys s).set i (v.exitEpoch, v.effectiveBalance) := by
  simp [keys, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    List.map_set]

private theorem keys_getElem? {s : BeaconState preset fork} {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v) :
    (keys s)[i]? = some (v.exitEpoch, v.effectiveBalance) := by
  simp [keys, found]

end Costs

/-! ## The bound carried through the block -/

section Bound

variable {start : BeaconState preset fork} {ceiling : Nat}

/-- The parameters that keep each churn at least one increment.

They also keep each exit that succeeds below the far future epoch. -/
private structure Rates (preset : Preset) (config : Config) : Prop where
  increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT
  minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
  maximum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT
  activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE
  delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- The bounds that a state keeps along the block, with a bound and a budget spent.

The bound covers the first epoch of a new exit, each exit epoch that is set and both queue ends.

The bound plus the cost still owed is at most the ceiling plus the cost owed at the start.

It adds the cost of the validators that joined, and the budget spent. -/
private structure Holds (config : Config) (start : BeaconState preset fork) (ceiling : Nat)
    (s : BeaconState preset fork) (r u : Nat) : Prop where
  opens : (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ r
  size : start.validators.data.size ≤ s.validators.data.size
  exits : ∀ k ∈ keys s, k.1 ≠ FAR_FUTURE_EPOCH → k.1.toNat ≤ r
  exitQueue : ∀ electra : .pectra ≤ fork, (s.earliestExitEpoch electra).toNat ≤ r
  consolidationQueue : ∀ electra : .pectra ≤ fork,
    (s.earliestConsolidationEpoch electra).toNat ≤ r
  churn : ∀ electra : .pectra ≤ fork, (s.exitBalanceToConsume electra).toNat ≤
    max (start.exitBalanceToConsume electra).toNat (exitChurnCeiling config s)
  potential : r + exitCost preset s ≤
    ceiling + exitCost preset start + exitCostFrom preset s start.validators.data.size + u

private theorem Holds.spend {s : BeaconState preset fork} {r u v : Nat}
    (holds : Holds config start ceiling s r u) (le : u ≤ v) : Holds config start ceiling s r v :=
  { holds with potential := Nat.le_trans holds.potential (by omega) }

/-- A state holds the bounds from itself, with the ceiling and nothing spent. -/
private theorem Holds.initial {state : BeaconState preset fork}
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    (exits : ExitsBelow state ceiling)
    (queues : ∀ electra : .pectra ≤ fork, (state.earliestExitEpoch electra).toNat ≤ ceiling ∧
      (state.earliestConsolidationEpoch electra).toNat ≤ ceiling) :
    Holds config state ceiling state ceiling 0 := by
  refine ⟨first, Nat.le_refl _, fun k member finite => ?_, fun electra => (queues electra).1,
    fun electra => (queues electra).2, fun _ => Nat.le_max_left _ _, by omega⟩
  obtain ⟨validator, inside, rfl⟩ := List.mem_map.mp member
  exact exits validator (Array.mem_toList_iff.mp inside) finite

/-- A step keeps the bounds, and spends at most a cost of the budget. -/
private def Moves (config : Config) (start : BeaconState preset fork) (ceiling cost : Nat)
    (a b : BeaconState preset fork) : Prop :=
  ∀ r u, Holds config start ceiling a r u → ∃ r', Holds config start ceiling b r' (u + cost)

private theorem Moves.refl (a : BeaconState preset fork) : Moves config start ceiling 0 a a :=
  fun r _ holds => ⟨r, holds⟩

private theorem Moves.trans {c d : Nat} {a b e : BeaconState preset fork}
    (one : Moves config start ceiling c a b) (two : Moves config start ceiling d b e) :
    Moves config start ceiling (c + d) a e := fun r u holds => by
  obtain ⟨r₁, middle⟩ := one r u holds
  obtain ⟨r₂, last⟩ := two r₁ (u + c) middle
  exact ⟨r₂, by rwa [Nat.add_assoc] at last⟩

private theorem Moves.trans₀ {a b e : BeaconState preset fork}
    (one : Moves config start ceiling 0 a b) (two : Moves config start ceiling 0 b e) :
    Moves config start ceiling 0 a e :=
  one.trans two

private theorem Moves.mono {c d : Nat} {a b : BeaconState preset fork} (le : c ≤ d)
    (moves : Moves config start ceiling c a b) : Moves config start ceiling d a b :=
  fun r u holds => by
    obtain ⟨r', after⟩ := moves r u holds
    exact ⟨r', after.spend (by omega)⟩

/-- A fold whose every step keeps the bounds for free keeps them for free. -/
private theorem Moves.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ a x b, step a x = .ok b → Moves config start ceiling 0 a b) {items : List α}
    {a b : BeaconState preset fork} (computed : items.foldlM step a = .ok b) :
    Moves config start ceiling 0 a b :=
  foldlM_ok_rel (Moves config start ceiling 0) Moves.refl Moves.trans₀ each computed

/-- A step that keeps the slot and the queues, and keeps each validator or appends new ones.

Its new validators have not started to exit.

A new validator owes its cost from the moment it joins. -/
private structure Plain (a b : BeaconState preset fork) : Prop where
  slot : b.slot = a.slot
  appended : ∃ extra, keys b = keys a ++ extra ∧ ∀ k ∈ extra, k.1 = FAR_FUTURE_EPOCH
  exitQueue : b.earliestExitEpoch = a.earliestExitEpoch
  consolidationQueue : b.earliestConsolidationEpoch = a.earliestConsolidationEpoch
  churn : b.exitBalanceToConsume = a.exitBalanceToConsume

private theorem Plain.refl (a : BeaconState preset fork) : Plain a a :=
  ⟨rfl, ⟨[], by simp, by simp⟩, rfl, rfl, rfl⟩

private theorem Plain.trans {a b c : BeaconState preset fork} (one : Plain a b)
    (two : Plain b c) : Plain a c := by
  obtain ⟨extra, keysOne, farOne⟩ := one.appended
  obtain ⟨more, keysTwo, farTwo⟩ := two.appended
  refine ⟨two.slot.trans one.slot, ⟨extra ++ more, by rw [keysTwo, keysOne, List.append_assoc],
    fun k member => ?_⟩, two.exitQueue.trans one.exitQueue,
    two.consolidationQueue.trans one.consolidationQueue, two.churn.trans one.churn⟩
  rcases List.mem_append.mp member with inside | inside
  · exact farOne k inside
  · exact farTwo k inside

/-- A step that keeps the registry, the slot and the queues is plain. -/
private theorem Plain.of_validators {a b : BeaconState preset fork}
    (validators : b.validators = a.validators := by rfl) (slot : b.slot = a.slot := by rfl)
    (exitQueue : b.earliestExitEpoch = a.earliestExitEpoch := by rfl)
    (consolidationQueue : b.earliestConsolidationEpoch = a.earliestConsolidationEpoch := by rfl)
    (churn : b.exitBalanceToConsume = a.exitBalanceToConsume := by rfl) : Plain a b :=
  ⟨slot, ⟨[], by simp [keys, validators], by simp⟩, exitQueue, consolidationQueue, churn⟩

/-- A plain step keeps the bounds for free. -/
private theorem Plain.moves {a b : BeaconState preset fork} (plain : Plain a b) :
    Moves config start ceiling 0 a b := fun r u holds => by
  obtain ⟨extra, keysEq, far⟩ := plain.appended
  have sized := holds.size
  rw [← length_keys a] at sized
  have owed : (extra.map (owedK preset)).sum = (extra.map (costK preset)).sum :=
    congrArg List.sum (List.map_congr_left fun k member => by simp [owedK, far k member])
  have grows : effectiveBalanceSum a ≤ effectiveBalanceSum b := by
    rw [effectiveBalanceSum_keys, effectiveBalanceSum_keys, keysEq, List.map_append,
      List.sum_append]
    omega
  refine ⟨r, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa [getCurrentEpoch, plain.slot] using holds.opens
  · rw [← length_keys b, keysEq, List.length_append]
    omega
  · intro k member set
    rw [keysEq] at member
    rcases List.mem_append.mp member with inside | inside
    · exact holds.exits k inside set
    · exact absurd (far k inside) set
  · intro electra
    rw [plain.exitQueue]
    exact holds.exitQueue electra
  · intro electra
    rw [plain.consolidationQueue]
    exact holds.consolidationQueue electra
  · intro electra
    rw [plain.churn]
    refine Nat.le_trans (holds.churn electra) (max_le_max (Nat.le_refl _) ?_)
    unfold exitChurnCeiling
    omega
  · have potential := holds.potential
    rw [exitCost_keys, exitCostFrom_keys] at potential ⊢
    rw [keysEq, List.map_append, List.map_append, List.sum_append, List.drop_append_of_le_length
      (by simpa using sized), List.sum_append, owed]
    omega

/-- A map that does not see the change at one position keeps its values. -/
private theorem map_set_of_eq {β : Type} {l : List (Epoch × Gwei)} {i : Nat}
    {x y : Epoch × Gwei} {f : Epoch × Gwei → β} (found : l[i]? = some y) (same : f x = f y) :
    (l.set i x).map f = l.map f := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_set]
  split
  · subst_vars
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
    simp [same, inside]
  · rfl

/-- A validator that starts to exit stops owing its cost, and the bound grows by that cost. -/
private theorem Holds.exit
    -- Two states, a bound, the budget spent, a position, an exit epoch and an effective balance.
    {a b : BeaconState preset fork} {r u i : Nat} {e : Epoch} {w : Gwei}
    -- The bounds hold at `a`, with the bound `r` and the budget `u` spent.
    (holds : Holds config start ceiling a r u)
    -- The slot stays.
    (slot : b.slot = a.slot)
    -- The validator at position `i` of `a` has no exit epoch and the effective balance `w`.
    (found : (keys a)[i]? = some (FAR_FUTURE_EPOCH, w))
    -- In `b`, the exit epochs and balances are those of `a`, but this validator now exits at `e`.
    (set : keys b = (keys a).set i (e, w))
    -- The new exit epoch is set.
    (started : e ≠ FAR_FUTURE_EPOCH)
    -- The new exit epoch is at most the bound plus the cost of the validator.
    (epoch : e.toNat ≤ r + costK preset (FAR_FUTURE_EPOCH, w))
    -- From Electra, the end of the exit queue is at most the bound plus that cost.
    (exitQueue : ∀ electra : .pectra ≤ fork,
      (b.earliestExitEpoch electra).toNat ≤ r + costK preset (FAR_FUTURE_EPOCH, w))
    -- From Electra, the end of the consolidation queue is at most the bound plus that cost.
    (consolidationQueue : ∀ electra : .pectra ≤ fork,
      (b.earliestConsolidationEpoch electra).toNat ≤ r + costK preset (FAR_FUTURE_EPOCH, w))
    -- From Electra, the churn carried is at most the start one or one churn bound at `a`.
    (churn : ∀ electra : .pectra ≤ fork, (b.exitBalanceToConsume electra).toNat ≤
      max (start.exitBalanceToConsume electra).toNat (exitChurnCeiling config a)) :
    -- The bounds hold at `b`, with the bound grown by the cost and the same budget spent.
    Holds config start ceiling b (r + costK preset (FAR_FUTURE_EPOCH, w)) u := by
  have inside : i < (keys a).length := (List.getElem?_eq_some_iff.mp found).1
  have costs : (keys b).map (costK preset) = (keys a).map (costK preset) := by
    rw [set]
    exact map_set_of_eq found rfl
  have sums : effectiveBalanceSum b = effectiveBalanceSum a := by
    rw [effectiveBalanceSum_keys, effectiveBalanceSum_keys, set,
      map_set_of_eq (x := (e, w)) found rfl]
  have owed := sum_set_add (l := (keys a).map (owedK preset)) (i := i) (by simpa using inside) 0
  have owedAt : ((keys a).map (owedK preset))[i]'(by simpa using inside) =
      costK preset (FAR_FUTURE_EPOCH, w) := by
    simp [(List.getElem?_eq_some_iff.mp found).2, owedK]
  have owedSet : (keys b).map (owedK preset) = ((keys a).map (owedK preset)).set i 0 := by
    rw [set, List.map_set]
    simp [owedK, started]
  refine ⟨?_, ?_, ?_, exitQueue, consolidationQueue, ?_, ?_⟩
  · have opens := holds.opens
    simp only [getCurrentEpoch, slot] at opens ⊢
    omega
  · rw [← length_keys b, set, List.length_set, length_keys]
    exact holds.size
  · intro k member finite
    rw [set] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · have := holds.exits k old finite
      omega
    · exact epoch
  · intro electra
    unfold exitChurnCeiling
    rw [sums]
    exact churn electra
  · have potential := holds.potential
    rw [exitCost_keys, exitCostFrom_keys] at potential ⊢
    rw [costs, owedSet]
    rw [owedAt] at owed
    omega

/-- A step that keeps each validator may move both queues, and spends the move from the budget. -/
private theorem Holds.shift
    -- Two states, a bound, the budget spent, and the move `c`.
    {a b : BeaconState preset fork} {r u c : Nat}
    -- The bounds hold at `a`, with the bound `r` and the budget `u` spent.
    (holds : Holds config start ceiling a r u)
    -- The slot stays.
    (slot : b.slot = a.slot)
    -- Each exit epoch and effective balance stays.
    (same : keys b = keys a)
    -- From Electra, the end of the exit queue is at most the bound plus `c`.
    (exitQueue : ∀ electra : .pectra ≤ fork, (b.earliestExitEpoch electra).toNat ≤ r + c)
    -- From Electra, the end of the consolidation queue is at most the bound plus `c`.
    (consolidationQueue : ∀ electra : .pectra ≤ fork,
      (b.earliestConsolidationEpoch electra).toNat ≤ r + c)
    -- From Electra, the churn carried is at most the start one or one churn bound at `a`.
    (churn : ∀ electra : .pectra ≤ fork, (b.exitBalanceToConsume electra).toNat ≤
      max (start.exitBalanceToConsume electra).toNat (exitChurnCeiling config a)) :
    -- The bounds hold at `b`, with the bound and the budget spent both grown by `c`.
    Holds config start ceiling b (r + c) (u + c) := by
  refine ⟨?_, ?_, ?_, exitQueue, consolidationQueue, ?_, ?_⟩
  · have opens := holds.opens
    simp only [getCurrentEpoch, slot] at opens ⊢
    omega
  · rw [← length_keys b, same, length_keys]
    exact holds.size
  · intro k member finite
    rw [same] at member
    have := holds.exits k member finite
    omega
  · intro electra
    unfold exitChurnCeiling
    rw [effectiveBalanceSum_keys, same, ← effectiveBalanceSum_keys]
    exact churn electra
  · have potential := holds.potential
    rw [exitCost_keys, exitCostFrom_keys] at potential ⊢
    rw [same]
    omega

end Bound

/-! ## The churn of the queues -/

section Churn

/-- A queue whose churn is at least one increment places an amount within its cost.

The churn left over is at most the larger of the one before and the churn. -/
private theorem placeInChurnQueue_bound {earliest first churn left₀ amount epoch left : UInt64}
    {r increment : Nat}
    -- The queue places the amount at `epoch` and leaves the churn `left`.
    (computed : placeInChurnQueue { epoch := earliest, churnLeft := left₀ } first churn amount =
        .ok { epoch := epoch, churnLeft := left })
    -- The increment is positive and at most the churn.
    (positive : 0 < increment) (least : increment ≤ churn.toNat)
    -- The earliest epoch and the first epoch are at most `r`.
    (earliestLe : earliest.toNat ≤ r) (firstLe : first.toNat ≤ r) :
    -- The epoch is at most `r` plus the amount in increments, plus one.
    epoch.toNat ≤ r + (amount.toNat / increment + 1) ∧
      -- The churn left is at most the larger of the churn before and the churn.
      left.toNat ≤ max left₀.toNat churn.toNat := by
  obtain ⟨placed, spent, last⟩ := placeInChurnQueue_spend computed
  have openLe : (max earliest first).toNat ≤ r := by
    rw [UInt64.toNat_max]
    omega
  have availableLe : (if earliest < max earliest first then churn else left₀).toNat ≤
      max left₀.toNat churn.toNat := by
    split <;> omega
  generalize (if earliest < max earliest first then churn else left₀) = available
    at spent availableLe
  have placed := UInt64.le_iff_toNat_le.mp placed
  rcases last with same | below
  · subst same
    rw [Nat.sub_self, Nat.zero_mul] at spent
    have := Nat.zero_le (amount.toNat / increment)
    constructor <;> omega
  · have epochs := epochs_le_div_add_one (epochs := epoch.toNat - (max earliest first).toNat)
      (amount := amount.toNat) positive least (by omega) below
    constructor <;> omega

/-- A churn of exits that is computed is at least one increment and at most one churn bound. -/
private theorem exitChurnLimitAtFork_bounds
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    -- The least churn is at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The largest churn of activations and exits is at least one increment.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The state `s` is of the fork, and `churn` is an amount of Gwei.
    {s : BeaconState preset fork} {churn : Gwei}
    -- The churn of exits computed from `s` is `churn`.
    (computed : exitChurnLimitAtFork config s = .ok churn) :
    -- The churn is at least one increment.
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ churn.toNat ∧
      -- The churn is at most one churn bound.
      churn.toNat ≤ exitChurnCeiling config s := by
  unfold exitChurnLimitAtFork at computed
  split at computed
  · obtain ⟨total, totalOk, -, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
    have totalLe := (getTotalActiveBalance_bounds totalOk).2
    obtain ⟨lower, upper⟩ := roundToIncrement_share_bounds (config := config) total
      config.CHURN_LIMIT_QUOTIENT_GLOAS increment minimum
    unfold exitChurnCeiling
    exact ⟨lower, by omega⟩
  · simp only [getActivationExitChurnLimit, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, wholeOk, rfl⟩ := computed
    obtain ⟨total, totalOk, -, rfl⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
    have totalLe := (getTotalActiveBalance_bounds totalOk).2
    obtain ⟨lower, upper⟩ := roundToIncrement_share_bounds (config := config) total
      config.CHURN_LIMIT_QUOTIENT increment minimum
    have maximum := UInt64.le_iff_toNat_le.mp maximum
    rw [UInt64.toNat_min]
    unfold exitChurnCeiling
    constructor <;> omega

variable {start : BeaconState preset fork} {ceiling : Nat}

/-- An exit churn spent within the bounds places its amount within its cost. -/
private theorem exitChurn_bound
    -- The rates of the preset and the configuration are in order.
    (rates : Rates preset config)
    -- The states `a` and `b` are of the same fork.
    {a b : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The values are the amount, the exit epoch `epoch`, the bound `r` and the budget `u` spent.
    {amount : Gwei} {epoch : Epoch} {r u : Nat}
    -- The bounds hold at `a`, with the bound `r` and the budget `u` spent.
    (holds : Holds config start ceiling a r u)
    -- The exit churn for the amount takes `a` to `b` and gives `epoch`.
    (computed : computeExitEpochAndUpdateChurn config a electra amount = .ok (b, epoch)) :
    -- `b` is `a` with a churn `left` carried and the exit queue ending at `epoch`.
    ∃ left, b = { a with
        exitBalanceToConsume := fun _ => left, earliestExitEpoch := fun _ => epoch } ∧
      -- The epoch is at most the bound plus the cost of the amount.
      epoch.toNat ≤ r + (amount.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) ∧
      -- The churn left over stays within the start one or one churn bound.
      left.toNat ≤ max (start.exitBalanceToConsume electra).toNat (exitChurnCeiling config a) := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨run, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  have firstLe := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have opens := holds.opens
  obtain ⟨lower, upper⟩ :=
    exitChurnLimitAtFork_bounds rates.increment rates.minimum rates.maximum run.perEpochChurnOk
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    UInt64.lt_iff_toNat_lt.mp rates.increment
  obtain ⟨epochLe, leftLe⟩ := placeInChurnQueue_bound run.placed positive lower
    (holds.exitQueue electra) (by omega)
  have carried := holds.churn electra
  exact ⟨run.left, rfl, epochLe, by omega⟩

/-- The latest exit epoch that is set stays within a bound that covers its start and each one. -/
private theorem foldl_latest_le {r : Nat} :
    ∀ (l : List Validator) (latest : Epoch), latest.toNat ≤ r →
      (∀ v ∈ l, v.exitEpoch.toNat ≤ r) →
      (l.foldl (fun latest v => max latest v.exitEpoch) latest).toNat ≤ r
  | [], _, le, _ => le
  | v :: rest, latest, le, each => by
    rw [List.foldl_cons]
    refine foldl_latest_le rest _ ?_ fun w member => each w (List.mem_cons_of_mem _ member)
    rw [UInt64.toNat_max]
    exact max_le le (each v List.mem_cons_self)

/-- Before Electra, an exit epoch lands at most one epoch past the bound.

That move of at most one epoch is within the cost of the exit. -/
private theorem exitQueueEpoch_bound {a : BeaconState preset fork} {epoch : Epoch} {r u : Nat}
    (holds : Holds config start ceiling a r u)
    (computed : exitQueueEpoch config a = .ok epoch) : epoch.toNat ≤ r + 1 := by
  simp only [exitQueueEpoch, bind_ok_iff, liftArith, mapError_ok_iff] at computed
  obtain ⟨earliest, earliestOk, _, _, rest⟩ := computed
  have earliestLe := (computeActivationExitEpoch_ok_iff.mp earliestOk).2
  have opens := holds.opens
  have latestLe := foldl_latest_le (r := r)
    (a.validators.data.toList.filter (·.exitEpoch != FAR_FUTURE_EPOCH)) earliest (by omega)
    (fun v member => by
      obtain ⟨inside, set⟩ := List.mem_filter.mp member
      exact holds.exits (v.exitEpoch, v.effectiveBalance) (List.mem_map_of_mem inside)
        (by simpa using set))
  generalize List.foldl (fun latest v => latest ⊔ v.exitEpoch) earliest
    (List.filter (fun x => x.exitEpoch != FAR_FUTURE_EPOCH) a.validators.data.toList) = latest
    at rest latestLe
  split at rest
  · obtain ⟨_, value⟩ := Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp rest)
    simp only [UInt64.toNat_one] at value
    omega
  · simp only [pure, Except.pure, Except.ok.injEq] at rest
    subst rest
    omega

end Churn

/-! ## Plain steps -/

section Plain

private theorem Plain.of_setValidator {a b : BeaconState preset fork} {i : ValidatorIndex}
    {old v : Validator} (found : getValidator a i = .ok old) (set : a.setValidator i v = .ok b)
    (exitSame : v.exitEpoch = old.exitEpoch)
    (balanceSame : v.effectiveBalance = old.effectiveBalance) : Plain a b := by
  rw [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff] at found
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  obtain ⟨_, at_⟩ := List.getElem?_eq_some_iff.mp (keys_getElem? found)
  refine ⟨rfl, ⟨[], ?_, by simp⟩, rfl, rfl, rfl⟩
  rw [keys_putValidator, exitSame, balanceSame, List.append_nil, ← at_, List.set_getElem_self]

private theorem Plain.setBalance {a b : BeaconState preset fork} {i : ValidatorIndex}
    {x : Gwei} (ok : a.setBalance i x = .ok b) : Plain a b := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact Plain.of_validators

private theorem Plain.increase {a b : BeaconState preset fork} {i : ValidatorIndex}
    {x : Gwei} (ok : increaseBalance a i x = .ok b) : Plain a b :=
  Plain.setBalance (increaseBalance_ok ok).choose_spec

private theorem Plain.decrease {a b : BeaconState preset fork} {i : ValidatorIndex}
    {x : Gwei} (ok : decreaseBalance a i x = .ok b) : Plain a b :=
  Plain.setBalance (decreaseBalance_ok ok).choose_spec

private theorem Plain.excess {a b : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} (ok : queueExcessActiveBalance a electra index = .ok b) :
    Plain a b := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact Plain.of_validators

private theorem Plain.compounding {a b : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} (ok : switchToCompoundingValidator a electra index = .ok b) :
    Plain a b := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  exact (Plain.of_setValidator run.validatorOk run.switchedOk rfl rfl).trans
    (Plain.excess run.queuedOk)

end Plain

/-! ## The steps that start an exit or move a queue -/

section Exits

variable {start : BeaconState preset fork} {ceiling : Nat}

/-- An exit queue within the bounds places an amount within its cost, and keeps the registry. -/
private theorem exitEpochAndUpdateChurnAtFork_bound
    -- The rates of the preset and the configuration are in order.
    (rates : Rates preset config)
    -- Two states, an amount, an exit epoch, a bound and the budget spent.
    {a b : BeaconState preset fork}
    {amount : Gwei} {epoch : Epoch} {r u : Nat}
    -- The bounds hold at `a`, with the bound `r` and the budget `u` spent.
    (holds : Holds config start ceiling a r u)
    -- The exit queue of the fork, for the amount, takes `a` to `b` and gives `epoch`.
    (computed : exitEpochAndUpdateChurnAtFork config a amount = .ok (b, epoch)) :
    -- The epoch is at most the bound plus the cost of the amount.
    epoch.toNat ≤ r + (amount.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) ∧
      -- The registry and the slot stay.
      b.validators = a.validators ∧ b.slot = a.slot ∧
      -- From Electra, the end of the exit queue is at most the bound plus that cost.
      (∀ electra : .pectra ≤ fork, (b.earliestExitEpoch electra).toNat ≤
        r + (amount.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1)) ∧
      -- The end of the consolidation queue stays.
      b.earliestConsolidationEpoch = a.earliestConsolidationEpoch ∧
      -- From Electra, the churn carried is at most the start one or one churn bound at `a`.
      ∀ electra : .pectra ≤ fork, (b.exitBalanceToConsume electra).toNat ≤
        max (start.exitBalanceToConsume electra).toNat (exitChurnCeiling config a) := by
  unfold exitEpochAndUpdateChurnAtFork at computed
  split at computed
  · obtain ⟨left, rfl, epochLe, leftLe⟩ := exitChurn_bound rates holds computed
    exact ⟨epochLe, rfl, rfl, fun _ => epochLe, rfl, fun _ => leftLe⟩
  · rename_i notElectra
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨queued, queueOk, rfl, rfl⟩ := computed
    have := exitQueueEpoch_bound holds queueOk
    have := Nat.zero_le (amount.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    exact ⟨by omega, rfl, rfl, fun electra => absurd electra notElectra, rfl,
      fun electra => absurd electra notElectra⟩

/-- An exit within the bounds keeps them, and its validator pays for the move of the queue. -/
private theorem moves_exit (rates : Rates preset config) {a b : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config a index = .ok b) :
    Moves config start ceiling 0 a b := by
  obtain ⟨v, found, ⟨-, rfl⟩ | ⟨far, queued, e, withdrawable, queue, delayed, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact Moves.refl _
  intro r u holds
  have removed : Holds config start ceiling (removeValidatorPqRegistration a index) r u :=
    ⟨holds.opens, holds.size, holds.exits, holds.exitQueue, holds.consolidationQueue, holds.churn,
      holds.potential⟩
  obtain ⟨epochLe, validators, slot, exitLe, consolidation, churnLe⟩ :=
    exitEpochAndUpdateChurnAtFork_bound rates removed queue
  rw [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff] at found
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  -- The withdrawal delay keeps the exit below the far future.
  have started : e ≠ FAR_FUTURE_EPOCH := by
    intro equal
    have fits := (Uint64.addChecked_ok_iff.mp delayed).1
    have farValue : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have := rates.delay
    rw [equal, farValue] at fits
    omega
  have keysQueued : keys queued = keys a := by simp [keys, validators]
  refine ⟨_, Holds.exit holds slot (i := index.toNat) (w := v.effectiveBalance)
    (by rw [keys_getElem? found, far]) (by rw [keys_putValidator, keysQueued]) started epochLe
    exitLe (fun electra => ?_) churnLe⟩
  have := removed.consolidationQueue electra
  show (queued.earliestConsolidationEpoch electra).toNat ≤ _
  rw [consolidation]
  omega

/-- A partial withdrawal moves the exit queue by at most its amount in increments, plus one.

It moves the queue with no exit, and it withdraws at most the balance of the validator.

Its amount counts up to a cap on the sum of the balances, which bounds what it withdraws. -/
private theorem moves_partialWithdrawal (rates : Rates preset config)
    {a b : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {validator : Validator} {amount owed : Gwei} {cap : Nat} (capped : balanceSum a ≤ cap)
    (computed : requestPartialWithdrawal config a electra index validator amount owed = .ok b) :
    Moves config start ceiling
      (min amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) a b := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨balance, read, kept, _, computed⟩ := computed
  split at computed
  · rename_i allowed
    simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨queued, epoch⟩, churned, _, _, _, _, rfl⟩ := computed
    intro r u holds
    obtain ⟨left, rfl, epochLe, leftLe⟩ := exitChurn_bound rates holds churned
    have bounded : balance.toNat ≤ cap := by
      obtain ⟨inside, found⟩ := Array.getElem?_eq_some_iff.mp (getBalance_eq_ok_iff.mp read)
      refine Nat.le_trans ?_ capped
      apply List.single_le_sum (fun _ _ => Nat.zero_le _)
      exact List.mem_map.mpr ⟨balance, found ▸ by simp, rfl⟩
    have below : (balance - kept).toNat ≤ balance.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at allowed
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt allowed.2)]
      exact Nat.sub_le _ _
    have smaller : (min (balance - kept) amount).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        min amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
      Nat.div_le_div_right (by rw [UInt64.toNat_min]; omega)
    refine ⟨_, Holds.shift holds rfl (by simp [keys]) (fun _ => ?_) (fun electra => ?_)
      (fun _ => leftLe)⟩
    · show epoch.toNat ≤ _
      omega
    · have := holds.consolidationQueue electra
      have := Nat.zero_le (min amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      show (a.earliestConsolidationEpoch electra).toNat ≤ _
      omega
  · cases computed
    exact (Moves.refl a).mono (Nat.zero_le _)

/-- A withdrawal request spends at most its amount in increments, plus one.

Its amount counts up to a cap on the sum of the balances. -/
private theorem moves_withdrawalRequest (rates : Rates preset config)
    {a b : BeaconState preset fork} {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    {cap : Nat} (capped : balanceSum a ≤ cap)
    (computed : processWithdrawalRequest config a electra request = .ok b) :
    Moves config start ceiling
      (min request.amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) a b := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact (Moves.refl _).mono (Nat.zero_le _)
  · exact (moves_exit rates exited).mono (Nat.zero_le _)
  · exact moves_partialWithdrawal rates capped withdrawn

/-- Withdrawal requests keep the balances, and count each amount up to a cap on their sum. -/
private theorem moves_withdrawalRequests (rates : Rates preset config)
    {electra : .pectra ≤ fork} {cap : Nat} :
    ∀ {requests : List WithdrawalRequest} {a b : BeaconState preset fork},
      balanceSum a ≤ cap →
      requests.foldlM (processWithdrawalRequest config · electra ·) a = .ok b →
      Moves config start ceiling ((requests.map fun request =>
        min request.amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1).sum) a b
  | [], a, b, _, computed => by
    cases computed
    exact Moves.refl a
  | x :: rest, a, b, capped, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, folded⟩ := computed
    have kept : balanceSum middle = balanceSum a := by
      simp only [balanceSum, processWithdrawalRequest_balances first]
    simpa using (moves_withdrawalRequest rates capped first).trans
      (moves_withdrawalRequests rates (kept ▸ capped) folded)

/-- Deposit requests keep the balances. -/
private theorem depositRequests_balanceSum {electra : .pectra ≤ fork}
    {requests : List DepositRequest} {a b : BeaconState preset fork}
    (computed : requests.foldlM (processDepositRequest · electra ·) a = .ok b) :
    balanceSum b = balanceSum a := by
  have kept := foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ _ ok => balances_processDepositRequest ok) computed
  simp only [balanceSum, kept]

/-- A consolidation churn above the activation balance places its source within its cost. -/
private theorem consolidationChurn_bound
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    -- The increment is at most the least balance to activate.
    (activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- Two states, from Electra, an amount, the churn, an epoch and a bound.
    {a b : BeaconState preset fork} {electra : .pectra ≤ fork} {amount churn : Gwei}
    {epoch : Epoch} {r : Nat}
    -- The bound covers the first epoch at which a new exit can take effect.
    (opens : (getCurrentEpoch a).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ r)
    -- The bound covers the end of the consolidation queue.
    (queue : (a.earliestConsolidationEpoch electra).toNat ≤ r)
    -- The consolidation churn of `a` is `churn`.
    (churnOk : getConsolidationChurnLimit config a = .ok churn)
    -- That churn is above the least balance to activate.
    (above : preset.MIN_ACTIVATION_BALANCE < churn)
    -- The consolidation churn for the amount takes `a` to `b` and gives `epoch`.
    (computed :
      computeConsolidationEpochAndUpdateChurn config a electra amount = .ok (b, epoch)) :
    -- The epoch is at most the bound plus the cost of the amount.
    epoch.toNat ≤ r + (amount.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) := by
  obtain ⟨run, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  -- The churn of the run is the one given.
  have used : run.perEpochChurn = churn := Except.ok.inj (run.perEpochChurnOk.symm.trans churnOk)
  have firstLe := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    UInt64.lt_iff_toNat_lt.mp increment
  have lower : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ run.perEpochChurn.toNat := by
    have := UInt64.le_iff_toNat_le.mp activation
    have := UInt64.lt_iff_toNat_lt.mp above
    rw [used]
    omega
  exact (placeInChurnQueue_bound run.placed positive lower queue (by omega)).1

/-- A consolidation that is accepted exits its source, which pays for the move of the queue. -/
private theorem moves_queueConsolidation
    -- The rates of the preset and the configuration are in order.
    (rates : Rates preset config)
    -- Two states, from Electra, the indices, the source validator and the churn.
    {a b : BeaconState preset fork} {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator} {churn : Gwei}
    -- The consolidation churn of `a` is `churn`.
    (churnOk : getConsolidationChurnLimit config a = .ok churn)
    -- That churn is above the least balance to activate.
    (above : preset.MIN_ACTIVATION_BALANCE < churn)
    -- The source index reads `source` in the registry.
    (sourceAt : a.validators.data[sourceIndex.toNat]? = some source)
    -- The source has no exit epoch yet.
    (stays : source.exitEpoch = FAR_FUTURE_EPOCH)
    -- Queueing the consolidation takes `a` to `b`.
    (computed : queueConsolidation config a electra sourceIndex source targetIndex = .ok b) :
    -- The step keeps the bounds and spends nothing of the budget.
    Moves config start ceiling 0 a b := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have fits := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).1
  intro r u holds
  have epochLe := consolidationChurn_bound rates.increment rates.activation
    holds.opens (holds.consolidationQueue _) churnOk above run.churned
  have set := run.writtenOk
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨inside, written⟩ := setValidatorAt_ok set
  unfold ConsolidationRun.result
  rw [written]
  -- The withdrawal delay keeps the exit below the far future.
  have started : run.churn.epoch ≠ FAR_FUTURE_EPOCH := by
    intro equal
    have farValue : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have := rates.delay
    rw [equal, farValue] at fits
    omega
  refine ⟨_, Holds.exit holds rfl (i := sourceIndex.toNat) (w := source.effectiveBalance)
    (by rw [keys_getElem? sourceAt, stays]) (keys_putValidator _ inside _) started epochLe
    (fun electra => ?_) (fun _ => epochLe) (fun electra => holds.churn electra)⟩
  have := holds.exitQueue electra
  have := Nat.zero_le (source.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
  show (a.earliestExitEpoch electra).toNat ≤ _
  simp only [costK]
  omega

/-- From PQ, a voluntary exit request keeps the bounds, and its validator pays for its move. -/
private theorem moves_voluntaryExitRequest (rates : Rates preset config)
    {a b : BeaconState preset fork} {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config a pq request = .ok b) :
    Moves config start ceiling 0 a b := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · exact Moves.refl _
  · exact moves_exit rates exited

/-- A consolidation request keeps the bounds, whether it switches, consolidates or does nothing. -/
private theorem moves_consolidationRequest (rates : Rates preset config)
    {a b : BeaconState preset fork} {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (computed : processConsolidationRequest config a electra request = .ok b) :
    Moves config start ceiling 0 a b := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact Moves.refl _
  · exact (Plain.compounding switched).moves
  · obtain ⟨churn, churnOk, above⟩ := accepted.churn
    exact moves_queueConsolidation rates churnOk above accepted.sourceAt accepted.sourceStays queued

end Exits

/-! ## The other steps of a block -/

section Others

private theorem Plain.add {a b : BeaconState preset fork} {key : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry a key credentials amount = .ok b) : Plain a b := by
  have pushed := addValidatorToRegistry_validators_eq_push ok
  have shape : b.slot = a.slot ∧ b.earliestExitEpoch = a.earliestExitEpoch ∧
      b.earliestConsolidationEpoch = a.earliestConsolidationEpoch ∧
      b.exitBalanceToConsume = a.exitBalanceToConsume := by
    obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨shape.1, ⟨[((getValidatorFromDeposit preset fork key credentials amount).exitEpoch,
    (getValidatorFromDeposit preset fork key credentials amount).effectiveBalance)],
    by simp [keys, pushed], by simp [getValidatorFromDeposit, DepositExtras.none]⟩, shape.2.1,
    shape.2.2.1,
    shape.2.2.2⟩

private theorem Plain.deposit {a b : BeaconState preset fork} {before : fork < .hegota}
    {deposit : Deposit} (ok : processDeposit config checks before a deposit = .ok b) :
    Plain a b := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  refine (Plain.of_validators : Plain a { a with eth1DepositIndex := fun _ => next }).trans ?_
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, pending⟩
  · exact Plain.refl _
  · exact Plain.of_validators
  · exact (Plain.add added).trans Plain.of_validators
  · rcases applyPendingDeposit_cases pending with rfl | ⟨_, raised⟩ | ⟨_, added⟩
    · exact Plain.refl _
    · exact Plain.increase raised
    · rw [depositExtras_of_lt_pq (Nat.lt_trans before (by decide))] at added
      exact Plain.add added

private theorem Plain.depositRequest {a b : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : DepositRequest} (ok : processDepositRequest a electra request = .ok b) :
    Plain a b := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  exact Plain.of_validators

private theorem Plain.withdrawals {a b : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals a capella payload = .ok b) : Plain a b := by
  have expected {a b : BeaconState preset fork} {expected : ExpectedWithdrawals}
      (applied : applyExpectedWithdrawals a capella expected = .ok b) : Plain a b := by
    apply applyExpectedWithdrawals_of_setters Plain Plain.refl Plain.trans
      (fun withdrawn => by rw [applyWithdrawal_eq withdrawn]; exact Plain.of_validators)
      _ _ _ _ _ _ applied
    all_goals exact fun _ _ => Plain.of_validators
  exact processWithdrawals_of Plain (Plain.refl _) (fun _ => expected) ok

private theorem Plain.blockExecution {a b : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine a body bellatrix = .ok b) : Plain a b :=
  processBlockExecution_of_writes Plain (Plain.refl _) Plain.trans Plain.withdrawals
    (fun _ _ => Plain.of_validators) ok

private theorem Plain.attestation {a b : BeaconState preset fork}
    {attestation : Attestation preset fork} {parentSlot : Slot}
    (ok : processAttestation config checks a parentSlot attestation = .ok b) : Plain a b := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have flagged : Plain a (setEpochParticipation a
        (attestation.data.target.epoch == getCurrentEpoch a) run.updated) := by
      rw [setEpochParticipation_eq]
      exact Plain.of_validators
    have raised := flagged.trans (Plain.increase run.raisedOk)
    rw [run.result_writes]
    exact raised.trans Plain.of_validators
  · obtain ⟨_, _, _, _, _, recorded, _⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept := recordPendingAttestation_ok recorded
    split at kept
    all_goals
      obtain ⟨_, rest⟩ := kept
      rw [← rest]
      exact Plain.of_validators

variable {start : BeaconState preset fork} {ceiling : Nat}

private theorem moves_slash (rates : Rates preset config) {a b : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config a index whistleblower = .ok b) :
    Moves config start ceiling 0 a b := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  -- The last steps change only the balances, the slashed balances and the builder payments.
  have tail : Plain run.marked b := by
    have chain := ((Plain.of_validators :
      Plain run.marked { run.marked with slashings := run.slashings }).trans
      (Plain.decrease run.loweredOk)).trans
      ((Plain.increase run.raisedOk).trans (Plain.increase run.whistleblowerPaidOk))
    rw [done, run.result_writes]
    exact chain.trans Plain.of_validators
  exact (moves_exit rates run.exitedOk).trans₀
    ((Plain.of_setValidator run.validatorOk run.markedOk rfl rfl).trans tail).moves

private theorem moves_proposerSlashing (rates : Rates preset config)
    {a b : BeaconState preset fork} {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks a slashing = .ok b) :
    Moves config start ceiling 0 a b := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact moves_slash rates slashed

private theorem moves_attesterSlashing (rates : Rates preset config)
    {a b : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks a slashing = .ok b) :
    Moves config start ceiling 0 a b := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_slashIfSlashable_rel (Moves config start ceiling 0) Moves.refl .trans₀
    (fun _ _ slashed => moves_slash rates slashed) folded

/-- The requests of a block before Gloas spend the cost of its withdrawal requests.

That cost counts each amount up to a cap on the sum of the balances where the requests start. -/
private theorem moves_executionRequests (rates : Rates preset config)
    {a b : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam} {cap : Nat} (capped : balanceSum a ≤ cap)
    (ok : processExecutionRequests config a body electra = .ok b) :
    Moves config start ceiling (partialExitCost preset cap body) a b := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  have cost : partialExitCost preset cap body =
      ((body.executionRequests electra).withdrawals.data.toList.map fun request =>
        min request.amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1).sum := by
    have notGloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le.mpr electra.2
    simp only [partialExitCost, blockWithdrawalRequests, notGloas, electra.1, ↓reduceDIte]
  rw [cost]
  have whole : Moves config start ceiling _ a b :=
    (Moves.foldlM (fun _ _ _ ok => (Plain.depositRequest ok).moves) deposits).trans
    ((moves_withdrawalRequests rates
        ((depositRequests_balanceSum deposits).trans_le capped) withdrawals).trans
      (Moves.foldlM (fun _ _ _ ok => moves_consolidationRequest rates ok) consolidations))
  exact whole.mono (by omega)

/-- From Gloas, the payload of the parent spends the cost of its withdrawal requests.

That cost counts each amount up to a cap on the sum of the balances before the payload. -/
private theorem moves_parentPayload (rates : Rates preset config)
    {a b : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {cap : Nat} (capped : balanceSum a ≤ cap)
    (ok : processParentExecutionPayload config checks a gloas body = .ok b) :
    Moves config start ceiling (partialExitCost preset cap body) a b := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations, requested, _,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, requestedOk,
      -, recorded⟩
  · exact (Moves.refl _).mono (Nat.zero_le _)
  have cost : partialExitCost preset cap body =
      ((body.parentExecutionRequests gloas).withdrawals.data.toList.map fun request =>
        min request.amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1).sum := by
    simp only [partialExitCost, blockWithdrawalRequests, gloas, ↓reduceDIte]
  rw [cost]
  have settledPlain : Plain a settled := by
    rw [settleParentPayment_eq settledOk]
    exact Plain.of_validators
  have settledCapped : balanceSum settled ≤ cap := by
    rw [settleParentPayment_eq settledOk]
    exact capped
  have builders := foldlM_ok_rel Plain Plain.refl Plain.trans (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_eq ok
      exact Plain.of_validators) buildersOk
  have exits := foldlM_ok_rel Plain Plain.refl Plain.trans (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact Plain.of_validators) exitsOk
  -- From PQ the voluntary exits of validators follow the PQ registrations.
  have registered : Plain exited { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations } := Plain.of_validators
  have voluntary := processParentVoluntaryExits_rel (Moves config start ceiling 0) Moves.refl
    (fun one two => one.trans₀ two) (moves_voluntaryExitRequest rates) requestedOk
  have last : Plain requested b := by
    rw [recorded]
    exact Plain.of_validators
  have whole := (settledPlain.moves (config := config) (start := start)
    (ceiling := ceiling)).trans <|
    (Moves.foldlM (fun _ _ _ ok => (Plain.depositRequest ok).moves) depositsOk).trans <|
    (moves_withdrawalRequests rates
      ((depositRequests_balanceSum depositsOk).trans_le settledCapped) withdrawalsOk).trans <|
    (Moves.foldlM (fun _ _ _ ok => moves_consolidationRequest rates ok) consolidationsOk).trans <|
    builders.moves.trans <| exits.moves.trans <| registered.moves.trans <|
    voluntary.trans last.moves
  exact whole.mono (by omega)

/-- The proposer slashings of a body, then attester slashings, keep the bounds and spend nothing. -/
private theorem moves_slashings (rates : Rates preset config) {body : BeaconBlockBody preset fork}
    {attesters : List (AttesterSlashing preset fork)} {a proposed b : BeaconState preset fork}
    (proposersOk : body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
      a = .ok proposed)
    (attestersOk : attesters.foldlM (processAttesterSlashing config checks) proposed = .ok b) :
    Moves config start ceiling 0 a b :=
  (Moves.foldlM (fun _ _ _ ok => moves_proposerSlashing rates ok) proposersOk).trans₀
    (Moves.foldlM (fun _ _ _ ok => moves_attesterSlashing rates ok) attestersOk)

/-- The operations of a block spend the cost of its withdrawal requests before Gloas only.

That cost counts each amount up to a cap on the sum of the balances where the requests start. -/
private theorem moves_operations (rates : Rates preset config)
    {a b : BeaconState preset fork} {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    {cap : Nat} (capped : ∀ (before : fork < .hegota) changed,
      RequestsStart config checks body parentSlot before a changed → balanceSum changed ≤ cap)
    (ok : processOperations config checks a body parentSlot = .ok b) :
    Moves config start ceiling
      (if .glamsterdam ≤ fork then 0 else partialExitCost preset cap body) a b := by
  have attestations {a b : BeaconState preset fork}
      (ok : body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
        a = .ok b) : Moves config start ceiling 0 a b :=
    Moves.foldlM (fun _ _ _ ok => (Plain.attestation ok).moves) ok
  have exits {a b : BeaconState preset fork}
      (ok : body.exits.toList.foldlM (processVoluntaryExit config checks) a =
        .ok b) : Moves config start ceiling 0 a b :=
    Moves.foldlM (fun _ _ _ ok => moves_exit rates (processVoluntaryExit_initiates ok)) ok
  have change {a b : BeaconState preset fork} {signed : SignedBLSToExecutionChange}
      (ok : processBlsToExecutionChange config checks a signed = .ok b) :
      Moves config start ceiling 0 a b := by
    obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
    have found := run.validatorOk
    have set := run.nextOk
    exact (Plain.of_setValidator found set rfl rfl).moves
  unfold processOperations at ok
  split at ok
  · rename_i gloas
    simp only [gloas, ↓reduceIte]
    obtain ⟨run, rfl⟩ := processOperationsGloas_steps ok
    rw [run.result_eq_changed]
    exact (moves_slashings rates run.proposerSlashedOk run.attesterSlashedOk).trans₀ <|
      (attestations run.attestedOk).trans₀ <| (exits run.exitedOk).trans₀ <|
      Moves.foldlM (fun _ _ _ ok => change ok) run.changedOk
  · rename_i gloas
    simp only [gloas, ↓reduceIte]
    simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at ok
    obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
      exitsOk, changed, changesOk, requestsOk⟩ := ok
    have changes : Moves config start ceiling 0 exited changed :=
      processBlsToExecutionChanges_step_of (Moves config start ceiling 0) Moves.refl Moves.trans₀
        change changesOk
    have requested : Moves config start ceiling (partialExitCost preset cap body) changed b := by
      split at requestsOk
      · exact moves_executionRequests rates (capped _ changed ⟨_, _, _, _, _, proposersOk,
          attestersOk, attestedOk, depositedOk, exitsOk, changesOk⟩) requestsOk
      · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
        exact requestsOk ▸ (Moves.refl _).mono (Nat.zero_le _)
    have whole : Moves config start ceiling _ a b :=
      (moves_slashings rates proposersOk attestersOk).trans <|
      (attestations attestedOk).trans <|
      (Moves.foldlM (fun _ _ _ ok => (Plain.deposit ok).moves) depositedOk).trans <|
      (exits exitsOk).trans <| changes.trans requested
    exact whole.mono (by omega)

/-- The steps of a block before its operations spend the cost of its withdrawal requests.

They spend it from Gloas only, with each amount counted up to a cap on the sum of the balances. -/
private theorem moves_operationsInput (rates : Rates preset config)
    {engine : ExecutionEngine preset fork} {a input : BeaconState preset fork}
    {block : BeaconBlock preset fork} {cap : Nat} (capped : balanceSum a ≤ cap)
    (started : OperationsInput config checks engine a block input) :
    Moves config start ceiling
      (if .glamsterdam ≤ fork then partialExitCost preset cap block.body else 0) a input := by
  obtain ⟨run, rfl⟩ := started.exists_run
  have paid : Moves config start ceiling
      (if .glamsterdam ≤ fork then partialExitCost preset cap block.body else 0) a
        run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · simp only [gloas, ↓reduceIte]
      exact moves_parentPayload rates capped (run.parentedOk gloas)
    · simp only [gloas, ↓reduceIte]
      rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact Moves.refl _
  have header : Plain run.parented run.headed := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq run.headedOk
    rw [same]
    exact Plain.of_validators
  have execution : Plain run.headed run.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact Plain.blockExecution (run.executedOk bellatrix)
    · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
      exact Plain.refl _
  have randao : Plain run.executed run.revealed := by
    obtain ⟨_, same⟩ := processRandao_eq run.revealedOk
    rw [same]
    exact Plain.of_validators
  have eth1 : Plain run.revealed run.voted := by
    by_cases early : fork < .hegota
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq (run.votedOk early)
      rw [← rest]
      exact Plain.of_validators
    · rw [run.votedSkipped (Nat.le_of_not_lt early)]
      exact Plain.refl _
  exact (paid.trans (header.trans (execution.trans (randao.trans eth1))).moves).mono
    (Nat.le_of_eq (Nat.add_zero _))

end Others

/-- The bounds of a block on both queues, the exit epochs and the churn carried for exits. -/
private theorem processBlock_exits_churn
    -- An engine, the states before and after, and a block.
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    -- The increment is at most the least churn.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The increment is at most the largest churn of activations and exits.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The increment is at most the least balance to activate.
    (activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- A ceiling.
    {ceiling : Nat}
    -- The ceiling covers the first epoch at which a new exit can take effect.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- Before the block, each exit epoch that is set is at most the ceiling.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- From Electra, the ends of the exit and consolidation queues are at most the ceiling.
    (queues : ∀ electra : .pectra ≤ fork, (state.earliestExitEpoch electra).toNat ≤ ceiling ∧
      (state.earliestConsolidationEpoch electra).toNat ≤ ceiling)
    -- A cap.
    {cap : Nat}
    -- The cap is at least the bound on the supply of the block.
    (capped : balanceSum state + pendingDepositSum state + blockDepositAmount block.body +
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        blockRewardCap preset state ≤ cap) :
    -- The bound plus the cost owed after is at most the ceiling, the cost owed before, new costs.
    ∃ reached, reached + exitCost preset after ≤
        ceiling + exitCost preset state + exitCostFrom preset after state.validators.data.size +
          partialExitCost preset cap block.body ∧
      -- The bound covers the first epoch at which a new exit can take effect.
      (getCurrentEpoch after).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ reached ∧
      -- The bound covers each exit epoch that is set after the block.
      (∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
        validator.exitEpoch.toNat ≤ reached) ∧
      -- From Electra, the bound covers the end of the exit queue.
      ∀ electra : .pectra ≤ fork, (after.earliestExitEpoch electra).toNat ≤ reached ∧
        -- The bound covers the end of the consolidation queue.
        (after.earliestConsolidationEpoch electra).toNat ≤ reached ∧
        -- The churn carried is at most the one before or one churn bound after.
        (after.exitBalanceToConsume electra).toNat ≤
          max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config after) := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have started := OperationsInput.of_run run.input
  have rates : Rates preset config := ⟨increment, minimum, maximum, activation, delay⟩
  have tail : Plain run.operated run.result := run.syncedStep_of Plain Plain.refl fun _ synced => by
    obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
    exact Plain.of_validators
  have whole := ((moves_operationsInput (start := state) (ceiling := ceiling) rates
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) capped))))
    started).trans (moves_operations rates (fun _ _ reached =>
      Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
        (processBlock_supply_le_cap_of_requestsStart computed started reached)) capped)
      run.operatedOk)).trans tail.moves
  obtain ⟨reached, final⟩ := whole ceiling 0 (Holds.initial first exits queues)
  have spent : 0 + ((if .glamsterdam ≤ fork then partialExitCost preset cap block.body else 0) +
      (if .glamsterdam ≤ fork then 0 else partialExitCost preset cap block.body) + 0) =
        partialExitCost preset cap block.body := by
    split <;> simp
  rw [spent] at final
  refine ⟨reached, final.potential, final.opens, fun validator member finite => final.exits _
    (List.mem_map_of_mem (Array.mem_toList_iff.mpr member)) finite,
    fun electra => ⟨final.exitQueue electra, final.consolidationQueue electra,
      final.churn electra⟩⟩


/-- A block raises the end of each exit queue, plus the cost still owed, by a bounded amount. -/
theorem processBlock_exits
    -- An engine, the states before and after, and a block.
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    -- The increment is at most the least churn.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The increment is at most the largest churn of activations and exits.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The increment is at most the least balance to activate.
    (activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The withdrawal delay is positive, so no exit that succeeds lands on the far future epoch.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- A ceiling.
    {ceiling : Nat}
    -- The ceiling covers the first epoch at which a new exit can take effect.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- Before the block, each exit epoch that is set is at most that ceiling.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- From Electra, the ends of the exit and consolidation queues are at most that ceiling too.
    (queues : ∀ electra : .pectra ≤ fork, (state.earliestExitEpoch electra).toNat ≤ ceiling ∧
      (state.earliestConsolidationEpoch electra).toNat ≤ ceiling)
    -- A cap on the sum of the balances where each withdrawal request of the block runs.
    {cap : Nat}
    -- The cap is at least the bound on the supply of the block.
    (capped : balanceSum state + pendingDepositSum state + blockDepositAmount block.body +
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        blockRewardCap preset state ≤ cap) :
    -- A bound plus the cost still owed is at most the ceiling plus the cost owed before.
    ∃ reached, reached + exitCost preset after ≤
        -- It adds the cost of the validators that joined in the block.
        ceiling + exitCost preset state + exitCostFrom preset after state.validators.data.size +
          -- It also adds the cost of the withdrawal requests of the block, with capped amounts.
          partialExitCost preset cap block.body ∧
      -- The bound also covers the first epoch at which a new exit can take effect.
      (getCurrentEpoch after).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ reached ∧
      -- The bound covers each exit epoch that is set after the block.
      (∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
        validator.exitEpoch.toNat ≤ reached) ∧
      -- From Electra, the bound covers the end of the exit queue.
      ∀ electra : .pectra ≤ fork, (after.earliestExitEpoch electra).toNat ≤ reached ∧
        -- The bound covers the end of the consolidation queue.
        (after.earliestConsolidationEpoch electra).toNat ≤ reached := by
  obtain ⟨reached, potential, opens, exited, queued⟩ := processBlock_exits_churn computed
    increment minimum maximum activation delay first exits queues capped
  exact ⟨reached, potential, opens, exited, fun electra =>
    ⟨(queued electra).1, (queued electra).2.1⟩⟩

/-- From Electra, the churn carried for exits after a block is within a bound. -/
theorem processBlock_exitBalanceToConsume_le
    -- An engine, the states before and after, and a block.
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    -- The increment is at most the least churn.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The increment is at most the largest churn of activations and exits.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The increment is at most the least balance to activate.
    (activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) :
    -- The churn carried is at most the larger of the one before and one churn bound after.
    (after.exitBalanceToConsume electra).toNat ≤
      max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config after) := by
  -- Any ceiling above every epoch of 64 bits meets the hypotheses on the queues.
  obtain ⟨_, _, _, _, queued⟩ := processBlock_exits_churn computed increment minimum maximum
    activation delay (ceiling := 2 ^ 64 + (getCurrentEpoch state).toNat + 1 +
      preset.MAX_SEED_LOOKAHEAD.toNat) (by omega)
    (fun validator _ _ => by have := validator.exitEpoch.toNat_lt; omega)
    (fun electra => ⟨by have := (state.earliestExitEpoch electra).toNat_lt; omega,
      by have := (state.earliestConsolidationEpoch electra).toNat_lt; omega⟩)
    (Nat.le_refl _)
  exact (queued electra).2.2

/-- At the turn of an attester slashing of a block, a bound covers the exits. -/
theorem slashingTurn_exits
    -- An engine, the state before the block, the state at the turn, a block and a position `j`.
    {engine : ExecutionEngine preset fork}
    {state turn : BeaconState preset fork} {block : BeaconBlock preset fork} {j : Nat}
    -- The turn is the state that the steps before the attester slashing at `j` reach.
    (turned : SlashingTurn config checks engine state block j turn)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    -- The increment is at most the least churn.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The increment is at most the largest churn of activations and exits.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The increment is at most the least balance to activate.
    (activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- A ceiling.
    {ceiling : Nat}
    -- The ceiling covers the first epoch of a new exit.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- Before the block, each exit epoch that is set is at most that ceiling.
    (exits : ExitsBelow state ceiling)
    -- From Electra so are the ends of both queues.
    (queues : ∀ electra : .pectra ≤ fork, (state.earliestExitEpoch electra).toNat ≤ ceiling ∧
      (state.earliestConsolidationEpoch electra).toNat ≤ ceiling)
    -- A cap is at least the sum of the balances before the block.
    {cap : Nat} (capped : balanceSum state ≤ cap) :
    -- The bound plus the cost still owed is at most the ceiling plus that cost before the block.
    ∃ reached, reached + exitCost preset turn ≤
        -- It adds the cost of the validators that joined.
        ceiling + exitCost preset state + exitCostFrom preset turn state.validators.data.size +
          -- From Gloas it adds the cost of the withdrawal requests of the parent payload, capped.
          (if .glamsterdam ≤ fork then partialExitCost preset cap block.body else 0) ∧
      -- The bound covers the first epoch of a new exit.
      (getCurrentEpoch turn).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ reached ∧
      -- The bound covers each exit epoch that is set at the turn.
      ExitsBelow turn reached ∧
      -- From Electra, the bound covers the end of the exit queue.
      ∀ electra : .pectra ≤ fork, (turn.earliestExitEpoch electra).toNat ≤ reached ∧
        -- The churn carried is at most the one before the block or the churn ceiling of the turn.
        (turn.exitBalanceToConsume electra).toNat ≤
          max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config turn) := by
  obtain ⟨input, proposed, started, proposersOk, attestersOk⟩ := turned
  rw [← Array.foldlM_toList] at proposersOk
  have rates : Rates preset config := ⟨increment, minimum, maximum, activation, delay⟩
  have whole := (moves_operationsInput (start := state) (ceiling := ceiling) rates capped
    started).trans (moves_slashings rates proposersOk attestersOk)
  obtain ⟨reached, final⟩ := whole ceiling 0 (Holds.initial first exits queues)
  simp only [Nat.zero_add, Nat.add_zero] at final
  refine ⟨reached, final.potential, final.opens, fun validator member finite => final.exits _
    (List.mem_map_of_mem (Array.mem_toList_iff.mpr member)) finite,
    fun electra => ⟨final.exitQueue electra, final.churn electra⟩⟩

end EthLib.Consensus
