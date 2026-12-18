module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Contracts.FirstDrop
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots
import Batteries.Data.UInt

/-!
# The round ledger of a branch

The first update of each key, and the cuts that charge its departure to the window.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Classical Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

section RunContracts
variable {g x y : ForkedBeaconState preset}

structure FirstUpdate {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high i : Nat) where
  outer : ForkedBeaconState preset
  after : ForkedBeaconState preset
  pre : Run config checks x outer
  post : Run config checks after y
  advanced : BeaconState preset outer.fork
  cached : BeaconState preset outer.fork
  middle : BeaconState preset outer.fork
  updated : BeaconState preset outer.fork
  next : Slot
  stepOk : advanceSlotAcross config checks outer = .ok after
  split : (pre.snoc (.slot stepOk)).append post = tail
  nextOk : addChecked outer.state.slot 1 = .ok next
  last : next % preset.SLOTS_PER_EPOCH = 0
  advancedOk : advanceSlot config checks outer.state = .ok advanced
  cachedOk : processSlot outer.state = .ok cached
  events : List (BalanceEvent preset)
  replay : epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, events)
  updateOk : processEffectiveBalanceUpdates middle = .ok updated
  finalValidators : advanced.validators = updated.validators
  beforeValidator : Validator
  afterValidator : Validator
  foundBefore : middle.validators.data[i]? = some beforeValidator
  foundAfter : updated.validators.data[i]? = some afterValidator
  actualUpdate : updatedEffectiveBalance preset
    (maxEffectiveBalanceAtFork preset outer.fork beforeValidator)
    ((middle.balances.data[i]?).getD 0) beforeValidator.effectiveBalance =
      .ok afterValidator.effectiveBalance
  decreases : afterValidator.effectiveBalance < beforeValidator.effectiveBalance
  noEarlier : ∀ j a b, pre.balancePath[j]? = some a →
    pre.balancePath[j + 1]? = some b → effectiveAt a i ≤ effectiveAt b i
  beforeFrame : beforeValidator.effectiveBalance.toNat = effectiveAt outer i
  prefixEvents : List (BalanceEvent preset)
  prefixReplay : pre.balanceEvents high = .ok prefixEvents
  gap : preset.downwardBand < beforeValidator.effectiveBalance.toNat -
    ((middle.balances.data[i]?.map UInt64.toNat).getD 0)
  resources : beforeValidator.effectiveBalance.toNat -
      ((middle.balances.data[i]?.map UInt64.toNat).getD 0) ≤
    (effectiveAt x i - actualBalanceAt x i) +
      ((prefixEvents ++ events).map (floorPenaltyDebit i)).sum +
      ((prefixEvents ++ events).map (floorPartialDebit (UInt64.ofNat i))).sum
/-- A first drop at a slot step yields the first update of the key, at every fork. -/
theorem firstUpdate_of_slot_replay_any_fork
    {g x outer after y : ForkedBeaconState preset} {tail : Run config checks x y}
    -- A run `shared` reaches `x`, and the branch runs `pre` to `outer`.
    (shared : Run config checks g x) (pre : Run config checks x outer)
    -- A run `post` goes from `after` to `y`.
    (post : Run config checks after y)
    -- The slot step from `outer`, with its fork upgrades, gives `after`.
    (ok : advanceSlotAcross config checks outer = .ok after)
    -- The prefix, the slot step and the rest make the branch `tail`.
    (split : (pre.snoc (.slot ok)).append post = tail)
    -- The run `shared` starts at a genesis state `g` built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- From Gloas, the registry after the slot has at most `2 ^ 40` keys.
    (small : .glamsterdam ≤ after.fork → after.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed outer.fork after.fork)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The key `i` and its validators at three states.
    (i : ValidatorIndex) (v u w : Validator)
    -- The key is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is `u` at `outer`.
    (located : outer.state.validators.data[i.toNat]? = some u)
    -- It is `w` after the slot.
    (final : after.state.validators.data[i.toNat]? = some w)
    -- The key is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- It is still unslashed after the slot.
    (clean : w.slashed = false)
    {advanced : BeaconState preset outer.fork}
    -- The slot processing at `outer`, before any fork upgrade, gives `advanced`.
    (advanceOk : advanceSlot config checks outer.state = .ok advanced)
    -- It lowers the effective balance of the key.
    (decreases : effectiveAt ⟨outer.fork, advanced⟩ i.toNat < effectiveAt outer i.toNat)
    -- Along the balance path of `pre`, the effective balance of the key never falls.
    (ordered : ∀ j a b, pre.balancePath[j]? = some a →
      pre.balancePath[j + 1]? = some b → effectiveAt a i.toNat ≤ effectiveAt b i.toNat)
    {prefixEvents : List (BalanceEvent preset)}
    -- The steps of `pre` that start by epoch `replayHigh + 1` replay to `prefixEvents`.
    (prefixReplay : pre.balanceEvents replayHigh = .ok prefixEvents)
    -- The epoch of `outer` is less than that of `x` plus the slashings vector less half of it.
    (short : (getCurrentEpoch outer.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat)
    -- The slot ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch after.state).toNat ≤ high + 1)
    -- After the slot, the key exits after `high + 1`.
    (retained : high + 1 < w.exitEpoch.toNat)
    -- The events of the slot step hold no fork crossing.
    (noCrossing : ∀ found, (Step.slot ok).balanceEvents = .ok found →
      ∀ e ∈ found, e.source ≠ .crossing)
    {low base quotient : Nat} {account : FloorAccount}
    -- A floor trace leads from the account of the key at `x`, with no debt, to `account`.
    (trace : FloorTrace low base quotient
      { balance := actualBalanceAt x i.toNat
        debt := 0
        high := effectiveAt x i.toNat
        slashedHigh := none } account)
    -- The balance of the account is that of the key at `outer`.
    (balance : account.balance = actualBalanceAt outer i.toNat)
    -- The account records no slashing.
    (unmarked : account.slashedHigh = none)
    -- The debt of the account is the penalty and partial debits of the prefix events.
    (debt : account.debt = (prefixEvents.map (floorPenaltyDebit i.toNat)).sum +
      (prefixEvents.map (floorPartialDebit i)).sum)
    -- The floor `low` and the high-water mark are at most the largest effective balance of `u`.
    (capped : max low account.high ≤ (maxEffectiveBalanceAtFork preset outer.fork u).toNat)
    -- The effective balance of the key at `outer` is at most the high-water mark.
    (covered : effectiveAt outer i.toNat ≤ account.high) :
    -- The branch has a first update of the key, at the replay horizon `replayHigh`.
    Nonempty (FirstUpdate tail replayHigh i.toNat) := by
  obtain ⟨next, cached, epoched, checked, last, cachedOk, epochOk, _finalSlot⟩ :=
    advanceSlot_decrease_last advanceOk decreases
  obtain ⟨middle, updated, events, replay, update, validators, balances⟩ :=
    epochBalanceReplay_result cached epoched epochOk
  have finalValidators : advanced.validators = updated.validators := by
    rw [_finalSlot]
    exact validators.symm
  have finalBalances : advanced.balances = middle.balances := by
    rw [_finalSlot]
    exact balances.symm
  have lower : effectiveAt ⟨outer.fork, updated⟩ i.toNat < effectiveAt outer i.toNat := by
    simpa only [effectiveAt, finalValidators] using decreases
  obtain ⟨before, amount, effective, found, owned, afterRead, scalar, smaller, frame, gap⟩ :=
    reachable_update_decrease_gap (shared.append pre) genesis caps aligned cachedOk
      epochOk replay update (Array.getElem?_eq_some_iff.mp located).1 lower
  have stepReplay := slot_epoch_events_eq ok cachedOk checked last replay advanceOk
    noCrossing
  have resource := slot_update_deficit_resources shared pre genesis caps ok
    small within delay
    stepReplay i v u w initial located final unslashed clean short high endEpoch retained
    (noCrossing _ stepReplay) trace balance unmarked debt capped covered advanceOk finalBalances
  refine ⟨{
    outer := outer, after := after, pre := pre, post := post,
    advanced := advanced, cached := cached, middle := middle, updated := updated,
    next := next, stepOk := ok, split := split, nextOk := checked, last := last,
    advancedOk := advanceOk, cachedOk := cachedOk, events := events, replay := replay,
    updateOk := update, finalValidators := finalValidators, beforeValidator := before,
    afterValidator := { before with effectiveBalance := effective }, foundBefore := found,
    foundAfter := afterRead, actualUpdate := ?_, decreases := smaller, noEarlier := ordered,
    beforeFrame := frame, prefixEvents := prefixEvents, prefixReplay := prefixReplay,
    gap := ?_, resources := ?_ }⟩
  · simpa only [owned, Option.getD_some] using scalar
  · simpa only [owned, Option.map_some, Option.getD_some] using gap
  · simpa only [actualBalanceAt, owned, Option.map_some, Option.getD_some, ← frame,
      UInt64.ofNat_toNat] using resource
/-- A first drop at a slot step yields the first update of the key, before Gloas. -/
theorem firstUpdate_of_slot_replay
    {g x outer after y : ForkedBeaconState preset} {tail : Run config checks x y}
    -- A run `shared` reaches `x`, and the branch runs `pre` to `outer`.
    (shared : Run config checks g x) (pre : Run config checks x outer)
    -- A run `post` goes from `after` to `y`.
    (post : Run config checks after y)
    -- The slot step from `outer`, with its fork upgrades, gives `after`.
    (ok : advanceSlotAcross config checks outer = .ok after)
    -- The prefix, the slot step and the rest make the branch `tail`.
    (split : (pre.snoc (.slot ok)).append post = tail)
    -- The run `shared` starts at a genesis state `g` built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The slot ends before Gloas.
    (early : after.fork < .glamsterdam)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The key `i` and its validators at three states.
    (i : ValidatorIndex) (v u w : Validator)
    -- The key is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is `u` at `outer`.
    (located : outer.state.validators.data[i.toNat]? = some u)
    -- It is `w` after the slot.
    (final : after.state.validators.data[i.toNat]? = some w)
    -- The key is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- It is still unslashed after the slot.
    (clean : w.slashed = false)
    {advanced : BeaconState preset outer.fork}
    -- The slot processing at `outer`, before any fork upgrade, gives `advanced`.
    (advanceOk : advanceSlot config checks outer.state = .ok advanced)
    -- It lowers the effective balance of the key.
    (decreases : effectiveAt ⟨outer.fork, advanced⟩ i.toNat < effectiveAt outer i.toNat)
    -- Along the balance path of `pre`, the effective balance of the key never falls.
    (ordered : ∀ j a b, pre.balancePath[j]? = some a →
      pre.balancePath[j + 1]? = some b → effectiveAt a i.toNat ≤ effectiveAt b i.toNat)
    {prefixEvents : List (BalanceEvent preset)}
    -- The steps of `pre` that start by epoch `replayHigh + 1` replay to `prefixEvents`.
    (prefixReplay : pre.balanceEvents replayHigh = .ok prefixEvents)
    -- The epoch of `outer` is less than that of `x` plus the slashings vector less half of it.
    (short : (getCurrentEpoch outer.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat)
    -- The slot ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch after.state).toNat ≤ high + 1)
    -- After the slot, the key exits after `high + 1`.
    (retained : high + 1 < w.exitEpoch.toNat)
    -- The events of the slot step hold no fork crossing.
    (noCrossing : ∀ found, (Step.slot ok).balanceEvents = .ok found →
      ∀ e ∈ found, e.source ≠ .crossing)
    {low base quotient : Nat} {account : FloorAccount}
    -- A floor trace leads from the account of the key at `x`, with no debt, to `account`.
    (trace : FloorTrace low base quotient
      { balance := actualBalanceAt x i.toNat
        debt := 0
        high := effectiveAt x i.toNat
        slashedHigh := none } account)
    -- The balance of the account is that of the key at `outer`.
    (balance : account.balance = actualBalanceAt outer i.toNat)
    -- The account records no slashing.
    (unmarked : account.slashedHigh = none)
    -- The debt of the account is the penalty and partial debits of the prefix events.
    (debt : account.debt = (prefixEvents.map (floorPenaltyDebit i.toNat)).sum +
      (prefixEvents.map (floorPartialDebit i)).sum)
    -- The floor `low` and the high-water mark are at most the largest effective balance of `u`.
    (capped : max low account.high ≤ (maxEffectiveBalanceAtFork preset outer.fork u).toNat)
    -- The effective balance of the key at `outer` is at most the high-water mark.
    (covered : effectiveAt outer i.toNat ≤ account.high) :
    -- The branch has a first update of the key, at the replay horizon `replayHigh`.
    Nonempty (FirstUpdate tail replayHigh i.toNat) :=
  firstUpdate_of_slot_replay_any_fork shared pre post ok split genesis caps aligned
    (registry_small_of_early early) (.inl (Nat.lt_trans early (by decide))) delay i v u w initial
    located final unslashed clean advanceOk decreases ordered prefixReplay short endEpoch retained
      noCrossing trace balance unmarked debt
    capped covered
theorem FirstUpdate.events_prefix
    {x y : ForkedBeaconState preset} {tail : Run config checks x y}
    {events : List (BalanceEvent preset)}
    (first : FirstUpdate tail high i)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events) :
    (first.prefixEvents ++ first.events) <+: events := by
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp first.stepOk
  have same : advanced = first.advanced := Except.ok.inj (advanceOk.symm.trans first.advancedOk)
  subst advanced
  obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
  have checked : liftAccessor (liftArith (Uint64.addChecked first.outer.state.slot 1)) =
      (Except.ok first.next : Except TransitionError Slot) := by
    simp [first.nextOk, liftArith, liftAccessor, Except.mapError]
  have stepEvents := Step.balanceEvents_epoch_slot first.stepOk first.cachedOk checked
    first.last first.replay first.advancedOk crossingOk
  have outerEpoch : (getCurrentEpoch first.outer.state).toNat ≤ high + 1 :=
    (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
      ((Run.nil.snoc (.slot first.stepOk)).append first.post).chainSteps)).trans endEpoch
  have prefixOk : (first.pre.snoc (.slot first.stepOk)).balanceEvents high =
      .ok (first.prefixEvents ++ (first.events ++ crossings)) := by
    simp only [Run.balanceEvents, first.prefixReplay, outerEpoch, ↓reduceIte,
      stepEvents, bind, Except.bind, pure, Except.pure]
  rw [← first.split] at replayed
  obtain ⟨before, beforeOk, initial⟩ :=
    (first.pre.snoc (.slot first.stepOk)).balanceEvents_prefix first.post high events replayed
  have equal := Except.ok.inj (beforeOk.symm.trans prefixOk)
  rw [equal, ← List.append_assoc] at initial
  exact (List.prefix_append _ _).trans initial
theorem prefix_resource_sum_le {α : Type} (carrier : Finset Nat)
    (parts : Nat → List α) (events : List α) (debit : Nat → α → Nat)
    (included : ∀ i ∈ carrier, parts i <+: events) :
    (∑ i ∈ carrier, ((parts i).map (debit i)).sum) ≤
      (events.map fun event => ∑ i ∈ carrier, debit i event).sum := by
  have point : (∑ i ∈ carrier, ((parts i).map (debit i)).sum) ≤
      ∑ i ∈ carrier, (events.map (debit i)).sum := by
    apply Finset.sum_le_sum
    intro i member
    exact ((included i member).sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have swap : (∑ i ∈ carrier, (events.map (debit i)).sum) =
      (events.map fun event => ∑ i ∈ carrier, debit i event).sum := by
    clear included point
    induction events with
    | nil => simp
    | cons event events ih => simp [Finset.sum_add_distrib, ih]
  exact point.trans_eq swap
structure LedgerCuts {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) where
  stops : (i : Nat) → Stop tail i
  cut : Nat → ForkedBeaconState preset
  headRun : (i : Nat) → Run config checks x (cut i)
  suffix : (i : Nat) → Run config checks (cut i) y
  split : ∀ i, (headRun i).append (suffix i) = tail
  retainedCut : ∀ i, (y.state.validators.data[i]?).any (fun v =>
    isActiveValidator v (getCurrentEpoch y.state)) → cut i = y ∧ HEq (headRun i) tail
  stoppedCut : ∀ i, ¬ (y.state.validators.data[i]?).any (fun v =>
    isActiveValidator v (getCurrentEpoch y.state)) →
    cut i = (stops i).state ∧ HEq (headRun i) (stops i).pre
def LedgerCuts.ofStops {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (stops : (i : Nat) → Stop tail i) : LedgerCuts tail := by
  let cuts (i : Nat) : (s : ForkedBeaconState preset) ×
      (pre : Run config checks x s) × {post : Run config checks s y // pre.append post = tail} :=
    if (y.state.validators.data[i]?).any (fun v =>
        isActiveValidator v (getCurrentEpoch y.state)) then
      ⟨y, tail, .nil, rfl⟩
    else ⟨(stops i).state, (stops i).pre, (stops i).post, (stops i).split⟩
  exact {
    stops := stops
    cut := fun i => (cuts i).1
    headRun := fun i => (cuts i).2.1
    suffix := fun i => (cuts i).2.2.val
    split := fun i => (cuts i).2.2.property
    retainedCut := fun i active => by
      dsimp only [cuts]
      rw [ite_eq_left active]
      exact ⟨rfl, HEq.rfl⟩
    stoppedCut := fun i inactive => by
      dsimp only [cuts]
      rw [ite_eq_right inactive]
      exact ⟨rfl, HEq.rfl⟩ }
/-- The round ledger of a branch, with the budgets of the Gloas flag `gloas`. -/
structure RoundLedgerWith (gloas : Bool) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high : Nat) extends LedgerCuts tail where
  falling : Finset Nat
  exactCarrier : ∀ i, i ∈ falling ↔ i < x.state.validators.data.size ∧
    (x.state.validators.data[i]?).any (fun v => isActiveValidator v (getCurrentEpoch x.state) &&
      !v.slashed && decide (v.exitEpoch = FAR_FUTURE_EPOCH ∨ horizonEnd x high < v.exitEpoch.toNat))
        ∧
    ((cut i).state.validators.data[i]?.map (·.slashed)).getD true = false ∧
    FirstDown (headRun i) i
  first : ∀ i, i ∈ falling → FirstUpdate (headRun i) high i
  a : Nat → Nat
  p : Nat → Nat
  exactA : ∀ i (member : i ∈ falling), a i = (effectiveAt x i - actualBalanceAt x i) +
    (((first i member).prefixEvents ++ (first i member).events).map (floorPenaltyDebit i)).sum
  exactP : ∀ i (member : i ∈ falling), p i =
    (((first i member).prefixEvents ++ (first i member).events).map
      (floorPartialDebit (UInt64.ofNat i))).sum
  aBound : (∑ i ∈ falling, a i) ≤
    startSlack x + windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1)
  pBound : (∑ i ∈ falling, p i) ≤ withdrawalBudgetWith (config := config) gloas x high
  countBound : falling.card ≤
    finalKeyCount preset (referenceStake x) (referenceCount x)
        (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1))
  roundBound : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * falling.card ≤
    roundingBudgetWith (config := config) gloas x high
  sourceFalling : Finset Nat
  exactSourceCarrier : ∀ i, i ∈ sourceFalling ↔ i < x.state.validators.data.size ∧
    NewReference x i ∧
    ((stops i).state.state.validators.data[i]?.map (·.slashed)).getD true = false ∧
    FirstDown (stops i).pre i
  sourceFirst : ∀ i, i ∈ sourceFalling → FirstUpdate (stops i).pre high i
  sourceA : Nat → Nat
  sourceP : Nat → Nat
  exactSourceA : ∀ i (member : i ∈ sourceFalling), sourceA i =
    (effectiveAt x i - actualBalanceAt x i) +
      (((sourceFirst i member).prefixEvents ++ (sourceFirst i member).events).map
        (floorPenaltyDebit i)).sum
  exactSourceP : ∀ i (member : i ∈ sourceFalling), sourceP i =
    (((sourceFirst i member).prefixEvents ++ (sourceFirst i member).events).map
      (floorPartialDebit (UInt64.ofNat i))).sum
  sourceABound : (∑ i ∈ sourceFalling, sourceA i) ≤
    startSlack x + windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1)
  sourcePBound : (∑ i ∈ sourceFalling, sourceP i) ≤
    withdrawalBudgetWith (config := config) gloas x high
  sourceCountBound : sourceFalling.card ≤
    finalKeyCount preset (referenceStake x) (referenceCount x)
        (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1))
  sourceRoundBound : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * sourceFalling.card ≤
    roundingBudgetWith (config := config) gloas x high
/-- The round ledger of a branch, with the budgets read without Gloas. -/
abbrev RoundLedger {x y : ForkedBeaconState preset} (tail : Run config checks x y) (high : Nat) :=
  RoundLedgerWith false tail high
/-- A sum over keys active at `x` is at most the sum over the active indices. -/
theorem initial_active_sum_le
    -- A set `carrier` of registry positions at `x`.
    {x : ForkedBeaconState preset} (carrier : Finset Nat)
    -- The registry at `x` has 64-bit positions.
    (indexable : x.state.RegistryIndexable)
    -- Each position of the carrier holds a validator active at `x`.
    (active : ∀ i ∈ carrier, ∃ v, x.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true)
    -- A weight `f` per position.
    (f : Nat → Nat) :
    -- The sum of `f` over the carrier is at most its sum over the active indices at `x`.
    (∑ i ∈ carrier, f i) ≤
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
        f i.toNat).sum := by
  have numeric : ∀ i ∈ carrier, (UInt64.ofNat i).toNat = i := by
    intro i member
    obtain ⟨v, found, _⟩ := active i member
    exact toNat_toUInt64_of_indexable indexable (Array.getElem?_eq_some_iff.mp found).1
  have subset : carrier.image UInt64.ofNat ⊆
      (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset := by
    intro index member
    obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨v, found, enabled⟩ := active i inside
    apply List.mem_toFinset.mpr
    exact (mem_getActiveValidatorIndices_of_indexable indexable).mpr
      ⟨v, by simpa only [numeric i inside] using found, enabled⟩
  have unique :=
    (getActiveValidatorIndices_sorted_of_indexable indexable (getCurrentEpoch x.state)).imp
      (fun {a b} less (same : a = b) => by subst same; exact UInt64.lt_irrefl _ less)
  rw [← List.sum_toFinset _ unique]
  have sumImage : (carrier.image UInt64.ofNat).sum (fun idx => f idx.toNat) =
      ∑ i ∈ carrier, f i := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i member
      rw [numeric i member]
    · intro i hi j hj same
      have equal := congrArg UInt64.toNat same
      simpa only [numeric i hi, numeric j hj] using equal
  rw [← sumImage]
  exact Finset.sum_le_sum_of_subset subset
theorem initial_active_slack_le
    {x : ForkedBeaconState preset} (carrier : Finset Nat)
    (indexable : x.state.RegistryIndexable)
    (active : ∀ i ∈ carrier, ∃ v, x.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true) :
    (∑ i ∈ carrier, (effectiveAt x i - actualBalanceAt x i)) ≤ startSlack x :=
  initial_active_sum_le carrier indexable active fun i => effectiveAt x i - actualBalanceAt x i
/-- A sum over unslashed keys active at `x` is at most the sum over the unslashed active indices. -/
theorem initial_unslashed_debit_le
    -- A set `carrier` of registry positions at `x`.
    {x : ForkedBeaconState preset} (carrier : Finset Nat)
    -- The registry at `x` has 64-bit positions.
    (indexable : x.state.RegistryIndexable)
    -- Each position of the carrier holds a validator active and unslashed at `x`.
    (active : ∀ i ∈ carrier, ∃ v, x.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true ∧ v.slashed = false)
    -- A weight `debit` per position.
    (debit : Nat → Nat) :
    -- The sum of `debit` over the carrier is at most its sum over the active indices at `x`.
    (∑ i ∈ carrier, debit i) ≤
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
        -- A slashed validator counts zero in that second sum.
        if (x.state.validators.data[i.toNat]?.map (·.slashed)).getD true then 0
          else debit i.toNat).sum := by
  have numeric : ∀ i ∈ carrier, (UInt64.ofNat i).toNat = i := by
    intro i member
    obtain ⟨v, found, _⟩ := active i member
    exact toNat_toUInt64_of_indexable indexable (Array.getElem?_eq_some_iff.mp found).1
  have subset : carrier.image UInt64.ofNat ⊆
      (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset := by
    intro index member
    obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨v, found, enabled, _⟩ := active i inside
    apply List.mem_toFinset.mpr
    exact (mem_getActiveValidatorIndices_of_indexable indexable).mpr
      ⟨v, by simpa only [numeric i inside] using found, enabled⟩
  have unique :=
    (getActiveValidatorIndices_sorted_of_indexable indexable (getCurrentEpoch x.state)).imp
      (fun {a b} less (same : a = b) => by subst same; exact UInt64.lt_irrefl _ less)
  rw [← List.sum_toFinset _ unique]
  have sumImage : (carrier.image UInt64.ofNat).sum (fun idx =>
      if (x.state.validators.data[idx.toNat]?.map (·.slashed)).getD true then 0
        else debit idx.toNat) = ∑ i ∈ carrier, debit i := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i member
      obtain ⟨v, found, _, unslashed⟩ := active i member
      simp [numeric i member, found, unslashed]
    · intro i hi j hj same
      have equal := congrArg UInt64.toNat same
      simpa only [numeric i hi, numeric j hj] using equal
  rw [← sumImage]
  exact Finset.sum_le_sum_of_subset subset
/-- A slot records no withdrawal event: its epoch passes and fork crossings pay no withdrawal. -/
theorem slot_events_no_withdrawals {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (_early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    ∀ e ∈ events, e.source ≠ .withdrawals :=
  slot_events_no_withdrawals_any_fork ok replayed
/-- Each step of a branch from a reachable start begins with 64-bit registry positions. -/
theorem run_steps_indexable {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (tail : Run config checks x y) :
    ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), tail.Contains step →
      u.state.RegistryIndexable := fun step member =>
  let ⟨pre, _, _⟩ := tail.contains_split step member
  (Run.invariant (Genesis.invariant genesis) (shared.append pre)).registryIndexable
/-- A step of a branch starts before Gloas when the flag is unset, and no later than the end. -/
private theorem contains_step_flagged {x y u v : ForkedBeaconState preset}
    {tail : Run config checks x y} {step : Step config checks u v} (member : tail.Contains step)
    {gloas : Bool} (flag : gloas = false → y.fork < .glamsterdam) :
    (gloas = false → u.fork < .glamsterdam) ∧
      (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch y.state).toNat := by
  obtain ⟨pre, post, -⟩ := tail.contains_split step member
  exact ⟨fun unset => Nat.lt_of_le_of_lt
      (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)) (flag unset),
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans step.chainStep.currentEpoch_le
      (currentEpoch_le_of_chainSteps post.chainSteps))⟩
/-- Partial calls due by a cutoff sum to at most the calls placed by the cutoff less the delay. -/
private theorem partial_calls_le_window (calls : List (IndexedDepartureCall preset config))
    -- A last epoch `cutoff`.
    (cutoff : Nat) :
    -- The partial calls, with no index, that are withdrawable by `cutoff` are summed.
    ((calls.filter fun called => called.index.isNone &&
      decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        cutoff)).map (·.call.amount.toNat)).sum ≤
    -- That sum is at most that of all calls placed by `cutoff` less the withdrawal delay.
    ((calls.filter fun called =>
        called.call.epoch.toNat ≤ cutoff - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat).map
      (·.call.amount.toNat)).sum := by
  induction calls with
  | nil => exact Nat.le_refl _
  | cons called rest ih =>
    by_cases due : called.call.epoch.toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ cutoff
    · have before : called.call.epoch.toNat ≤
          cutoff - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
      cases indexed : called.index.isNone <;> simp [due, before, indexed] <;> omega
    · by_cases before : called.call.epoch.toNat ≤
          cutoff - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <;>
        simp [due, before] <;> omega
private theorem initial_partials_at_L (x : ForkedBeaconState preset) (high : Nat)
    (electra : .pectra ≤ x.fork) :
    (((x.state.pendingPartialWithdrawals electra).data.toList.filter
      (fun entry => entry.withdrawableEpoch.toNat ≤ horizonEnd x high)).map (·.amount.toNat)).sum =
      duePartialWithdrawals x (driftHorizon x high) := by
  unfold duePartialWithdrawals
  simp only [electra, ↓reduceDIte]
  generalize (x.state.pendingPartialWithdrawals electra).data.toList = entries
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    by_cases due : entry.withdrawableEpoch.toNat ≤ horizonEnd x high
    · simpa [due, horizonEnd] using congrArg (entry.amount.toNat + ·) ih
    · simpa [due, horizonEnd] using ih
private theorem initial_partials_le_Pp (x : ForkedBeaconState preset) (high : Nat)
    (electra : .pectra ≤ x.fork) :
    (((x.state.pendingPartialWithdrawals electra).data.toList.filter
      (fun entry => entry.withdrawableEpoch.toNat ≤ high + 1)).map (·.amount.toNat)).sum ≤
      duePartialWithdrawals x (driftHorizon x high) := by
  rw [← initial_partials_at_L x high electra]
  have horizon : high + 1 ≤ horizonEnd x high := by unfold horizonEnd driftHorizon; omega
  generalize (x.state.pendingPartialWithdrawals electra).data.toList = entries
  induction entries with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    by_cases due : entry.withdrawableEpoch.toNat ≤ high + 1
    · have later := due.trans horizon
      simp [due, later]; omega
    · by_cases later : entry.withdrawableEpoch.toNat ≤
        horizonEnd x high <;> simp [due, later] <;> omega
/-- From Electra, the exit churn of a state within the ceiling fits the later exit flow. -/
private theorem exit_site_opened_rate (x : ForkedBeaconState preset) (high : Nat)
    -- The start `x` is from Electra, and `s` is a state at any fork.
    (electra : .pectra ≤ x.fork) {fork : Fork} {s : BeaconState preset fork}
    -- If the flag `gloas` is unset, `s` is before Gloas.
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam) {total rate : Gwei}
    -- The total active balance of `s` is `total`.
    (read : getTotalActiveBalance s = .ok total)
    -- The exit churn of `s` is `rate`, and `atEpoch` is a window epoch.
    (computed : exitChurnLimitAtFork config s = .ok rate) (atEpoch : Nat)
    -- The total fits the ceiling `T_plus` of window epoch `atEpoch`.
    (ceiling : total.toNat ≤ stakeCeilingAtWith config gloas x high atEpoch) :
    -- Take an epoch `n` at least `atEpoch` epochs after the epoch of `x`.
    ∀ n, atEpoch ≤ n - (getCurrentEpoch x.state).toNat →
      -- The rate is at most the exit flow of the window at `n`.
      rate.toNat ≤ exitFlowAtWith (config := config) gloas x high
        (n - (getCurrentEpoch x.state).toNat) := by
  intro n later
  have rateBound := exitChurnLimitAtFork_le_exitChurnFor flag read computed
  have stake := ceiling.trans (ceilingAtWith_mono (config := config) electra gloas high later)
  have bound := rateBound.trans (exitChurnFor_mono gloas stake)
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config x high = 0 := by simp [preElectraEpochs, notBefore]
  simpa only [exitFlowAtWith, exitFlowWith, zero, Nat.not_lt_zero, ↓reduceIte] using bound
/-- From Electra, the rate of an exit call within the ceiling fits the epochs it fills. -/
private theorem exit_call_opened_rate (x : ForkedBeaconState preset) (high : Nat)
    -- The start `x` is from Electra, and `s` is a state at any fork.
    (electra : .pectra ≤ x.fork) {fork : Fork} {s : BeaconState preset fork}
    -- If the flag `gloas` is unset, `s` is before Gloas, and `call` is a call of a departure queue.
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam) (call : DepartureQueueCall)
    -- The first epoch of the call is the activation-exit epoch of the epoch of `s`.
    (first : computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first)
    -- The rate of the call is the exit churn of `s`.
    (computed : exitChurnLimitAtFork config s = .ok call.rate) {total : Gwei}
    -- The total active balance of `s` is `total`.
    (read : getTotalActiveBalance s = .ok total)
    -- The total fits the ceiling `T_plus` at the epoch of `s`.
    (ceiling : total.toNat ≤ stakeCeilingAtWith config gloas x high
      ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat)) :
    -- Take an epoch `n` from the first epoch of the call to its exit, after the open queue epoch.
    ∀ n, call.first.toNat ≤ n → call.earliest.toNat < n → n ≤ call.epoch.toNat →
      -- The rate of the call is at most the exit flow of the window at `n`.
      call.rate.toNat ≤ exitFlowAtWith (config := config) gloas x high
        (n - (getCurrentEpoch x.state).toNat) := by
  intro n opened _ _
  have firstEpoch := (computeActivationExitEpoch_ok_iff.mp first).2
  apply exit_site_opened_rate x high electra gloas flag read computed _ ceiling n
  omega
/-- Each step of a branch starts where the total active balance fits the ceiling of its epoch. -/
theorem stepTotal_le_ceilingOn {g x y : ForkedBeaconState preset}
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The flag `gloas` must be set if the branch reaches Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀
    -- A step leads from `u` to `v`.
    {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x) (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at each earlier state of the branch.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → Run config checks u y →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    {u v : ForkedBeaconState preset} (step : Step config checks u v)
    -- It belongs to the branch.
    (member : tail.Contains step)
    (pq : PqGuard shared tail)
    -- The total active balance at `u` is `total`.
    {total : Gwei} (read : getTotalActiveBalance u.state = .ok total) :
    -- That total fits the ceiling `T_plus` at the epoch of `u`.
    total.toNat ≤ stakeCeilingAtWith config gloas x high
      ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) := by
  obtain ⟨pre, post, -⟩ := tail.contains_split step member
  -- The step starts on a prefix of the branch, so before Gloas when the branch ends before it.
  have uFork : gloas = false → u.fork < .glamsterdam := fun unset => Nat.lt_of_le_of_lt
    (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)) (flag unset)
  -- The run to `u` is guarded, since the step and the rest of the branch follow it.
  have uGuard := pq.before pre ((Run.nil.snoc step).append post)
  have epochOrder : (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch y.state).toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans step.chainStep.currentEpoch_le
      (currentEpoch_le_of_chainSteps post.chainSteps))
  have stake := (activeStake_le_ceilingOn shared genesis pre electra gloas uFork uGuard.1
    uGuard.sharedKeys uGuard.2.2.1 high
    (epochOrder.trans endpoint) guard maxAligned unit
    (fun head headFork => others head headFork)
    (fun path reach pathFork earlier total read =>
      floor path (reach.append ((Run.nil.snoc step).append post)) pathFork
        (earlier.trans_le epochOrder) total read)).1
  have value := (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok read)).2.2
  rw [value]
  exact max_le (unit.trans (ceilingAtWith_mono electra gloas high (Nat.zero_le _))) stake
/-- Each step of a branch starts where the total active balance fits the ceiling of its epoch. -/
theorem stepTotal_le_ceiling {g x y : ForkedBeaconState preset}
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The flag `gloas` must be set if the branch reaches Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀
    -- A step leads from `u` to `v`.
    {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x) (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at states from `x` of earlier epochs.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    {u v : ForkedBeaconState preset} (step : Step config checks u v)
    -- It belongs to the branch.
    (member : tail.Contains step)
    (pq : PqGuard shared tail)
    -- The total active balance at `u` is `total`.
    {total : Gwei} (read : getTotalActiveBalance u.state = .ok total) :
    -- That total fits the ceiling `T_plus` at the epoch of `u`.
    total.toNat ≤ stakeCeilingAtWith config gloas x high
      ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) :=
  stepTotal_le_ceilingOn shared genesis tail electra gloas flag high endpoint guard maxAligned
    unit others (fun path _ => floor path) step member pq read
/-- Partials paid in a branch from Electra within its ceilings fit the withdrawal budget. -/
private theorem run_partials_le_paid (x : ForkedBeaconState preset) (high : Nat)
    -- The start `x` is from Electra.
    (electra : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    -- The branch `tail` goes from `x` to `y`, and the flag `gloas` must be set if it reaches Gloas.
    (tail : Run config checks x y) (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (within : PqUncrossed x.fork y.fork)
    -- Each step of the branch starts with 64-bit registry positions.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The branch ends by the last epoch that the budgets read.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ horizonEnd x high)
    -- At each step of the branch, the total active balance fits the ceiling `T_plus` of its epoch.
    (ceilings : ∀ {u v} (step : Step config checks u v), tail.Contains step →
      ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤
        stakeCeilingAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat)) :
    -- The partial payments of all keys over the events fit the withdrawal budget.
    (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
      floorPartialDebit (UInt64.ofNat i) e).sum ≤
        withdrawalBudgetWith (config := config) gloas x high := by
  obtain ⟨calls, trace, firsts, rates, partials⟩ := run_partial_queue_trace_any_fork
    (ceilingValue := stakeCeilingAtWith config gloas x high)
    (exitEnvelope := exitFlowAtWith (config := config) gloas x high)
    gloas (fun flag => exit_call_opened_rate x high electra gloas flag)
    high (horizonEnd x high) electra tail flag within indexable replayed endpoint
    ceilings
  rw [initial_partials_at_L x high electra] at partials
  have selected := partial_calls_le_window calls (horizonEnd x high)
  -- The calls withdrawable by the window's end are at most a delay before it.
  have bound := trace_window_envelope_from trace
    (fun n => exitFlowAtWith (config := config) gloas x high
      (n - (getCurrentEpoch x.state).toNat))
    (getCurrentEpoch x.state).toNat
    (horizonEnd x high - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (by
      intro call member
      obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
      exact firsts called present)
    (by
      intro call member
      obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
      exact rates called present)
  have start : (x.state.earliestExitEpoch electra).toNat = exitQueueStart x := by
    simp [exitQueueStart, electra]
  have carry : (x.state.exitBalanceToConsume electra).toNat = exitBalanceCarry x := by
    simp [exitBalanceCarry, electra]
  rw [start, carry, List.filter_map, List.map_map] at bound
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config x high = 0 := by simp [preElectraEpochs, notBefore]
  unfold withdrawalBudgetWith
  rw [zero, Nat.add_zero]
  by_cases due : exitQueueStart x + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      horizonEnd x high
  · rw [ite_eq_left (by omega)] at bound
    rw [ite_eq_left due]
    exact partials.trans (Nat.add_le_add_left (selected.trans bound) _)
  · rw [ite_eq_right due]
    by_cases short : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ horizonEnd x high
    · -- The queue starts after the last epoch that the delay leaves, so no call is withdrawable.
      rw [ite_eq_right (by omega)] at bound
      exact partials.trans (Nat.add_le_add_left (selected.trans bound) _)
    · -- The delay is longer than the window, so no call is withdrawable within it.
      have none : (calls.filter fun called => called.index.isNone &&
          decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            horizonEnd x high)) = [] :=
        List.filter_eq_nil_iff.mpr fun called _ => by simp; omega
      rw [none] at partials
      simpa using partials
/-- Partial withdrawals paid in a branch from Electra fit the withdrawal budget. -/
theorem run_partials_le_paid_of_endpoint_floorOn
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The flag `gloas` must be set if the branch reaches Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The run meets the guard of PQ.
    (pq : PqGuard shared tail) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x) (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at each earlier state of the branch.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → Run config checks u y →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The partial payments of all keys over the events fit the withdrawal budget.
    (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
      floorPartialDebit (UInt64.ofNat i) e).sum ≤
        withdrawalBudgetWith (config := config) gloas x high := by
  exact run_partials_le_paid x high electra tail gloas flag pq.1
    (run_steps_indexable shared genesis tail)
    replayed (endpoint.trans (by unfold horizonEnd driftHorizon; omega))
    (fun step member _ read => stepTotal_le_ceilingOn shared genesis tail electra gloas flag high
      endpoint guard maxAligned unit others floor step member pq read)
/-- Partial withdrawals paid in a branch from Electra fit the withdrawal budget. -/
theorem run_partials_le_paid_of_endpoint_floorWith
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The flag `gloas` must be set if the branch reaches Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The run meets the guard of PQ.
    (pq : PqGuard shared tail) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x) (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at states from `x` of earlier epochs.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The partial payments of all keys over the events fit the withdrawal budget.
    (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
      floorPartialDebit (UInt64.ofNat i) e).sum ≤
        withdrawalBudgetWith (config := config) gloas x high :=
  run_partials_le_paid_of_endpoint_floorOn shared genesis tail electra gloas flag pq high
    endpoint guard maxAligned unit others (fun path _ => floor path) replayed
/-- Partials paid in a branch from Electra to before Gloas fit the withdrawal budget. -/
theorem run_partials_le_paid_of_endpoint_floor
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The branch ends before Gloas.
    (early : y.fork < .glamsterdam) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAt config x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAt config x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      u.fork < .glamsterdam → (getCurrentEpoch u.state).toNat ≤ high + 1 → ∀ found,
        head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowance preset config (referenceCount x) (scheduledActivationCount x)
            (unassignedPreStake x) (fundingCarry x) (exitedSlashableCount x)
            (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at states from `x` of earlier epochs.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → u.fork < .glamsterdam →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAt config x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The partial payments of all keys over the events fit the withdrawal budget.
    (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
      floorPartialDebit (UInt64.ofNat i) e).sum ≤ withdrawalBudget (config := config) x high :=
  run_partials_le_paid_of_endpoint_floorWith shared genesis tail electra false (fun _ => early)
    (.of_lt_pq (Nat.lt_trans early (by decide))) high endpoint guard maxAligned unit
    (fun head headFork _ => others head (headFork rfl))
    (fun path pathFork => floor path (pathFork rfl)) replayed
/-- Departure charges and partial payments from Electra fit the due partials and the queues. -/
private theorem run_joint_departures_high_scalar (x : ForkedBeaconState preset) (high : Nat)
    -- The start `x` is from Electra.
    (electra : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    -- The branch `tail` goes from `x` to `y`, and the flag `gloas` must be set if it reaches Gloas.
    (tail : Run config checks x y) (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The run does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- Each step of the branch starts with 64-bit registry positions.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- At each step of the branch, the total active balance fits the ceiling `T_plus` of its epoch.
    (ceilings : ∀ {u v} (step : Step config checks u v), tail.Contains step →
      ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤
        stakeCeilingAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat)) :
    -- Sum the departure charges of the branch that exit by `high + 1`.
    ((tail.departureCharges.filter fun charge => charge.epoch ≤ high + 1).map (·.amount)).sum +
      -- Add the partial payments of all keys over the events.
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        -- The total is at most the due partials and the queue carries at `x`, plus the terms below.
        floorPartialDebit (UInt64.ofNat i) e).sum ≤ duePartialWithdrawals x (driftHorizon x high) +
          queueCarry x high +
      -- Count the epochs from the later of the epoch of `x` and the exit queue start to `high + 1`.
      (high + 2 - max (getCurrentEpoch x.state).toNat (exitQueueStart x)) *
        -- Each adds the exit cap at the ceiling `T_plus` of the last epoch that the budgets read.
        exitCapFor preset config gloas
          (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)) +
      -- Count the epochs to `high + 1` from the later of `x`'s epoch and the consolidation start.
      (high + 2 - max (getCurrentEpoch x.state).toNat (consolidationQueueStart x)) *
        -- Each adds the consolidation flow of the first window epoch.
        consolidationFlowAtWith (config := config) gloas x high 0 := by
  have initial := initial_partials_le_Pp x high electra
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config x high = 0 := by simp [preElectraEpochs, notBefore]
  -- Each step starts at an epoch of the window, so its stake fits the last ceiling.
  have lastCeiling {u v : ForkedBeaconState preset} (step : Step config checks u v)
      (member : tail.Contains step) {total : Gwei}
      (read : getTotalActiveBalance u.state = .ok total) :
      total.toNat ≤ stakeCeilingAtWith config gloas x high (driftHorizon x high + 1) := by
    have index : (getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat ≤
        driftHorizon x high + 1 := by
      have order := (contains_step_flagged member flag).2
      unfold driftHorizon
      omega
    exact (ceilings step member total read).trans (ceilingAtWith_mono electra gloas high index)
  have bound :=
    run_joint_partial_window_cap tail electra within replayed endpoint
      (consolidationFlowAtWith (config := config) gloas x high 0)
      (exitCapFor preset config gloas
        (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)))
      indexable
      (by
        intro u v step member rate computed
        obtain ⟨total, read⟩ := exitChurnLimitAtFork_total_any_fork computed
        exact (exitChurnLimitAtFork_le_exitChurnFor (contains_step_flagged member flag).1 read
          computed).trans ((exitChurnFor_le_exitCapFor gloas _).trans
            (exitCapFor_mono gloas (lastCeiling step member read))))
      (by
        intro u v step member _ total read rate computed
        have bound := (consolidationChurnLimit_le_consolidationChurnFor
          (contains_step_flagged member flag).1 read computed).trans
          (consolidationChurnFor_mono gloas (lastCeiling step member read))
        simpa only [consolidationFlowAtWith, consolidationFlowWith, zero, Nat.lt_irrefl,
          ↓reduceIte] using bound)
  simp only [queueCarry, exitQueueStart, consolidationQueueStart, electra, ↓reduceDIte]
  omega
/-- Departure charges and partial payments of a branch from Electra fit the departure budget. -/
private theorem run_joint_departures_high_budget (x : ForkedBeaconState preset) (high : Nat)
    -- The start `x` is from Electra.
    (electra : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    -- The branch `tail` goes from `x` to `y`, and the flag `gloas` must be set if it reaches Gloas.
    (tail : Run config checks x y) (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The run does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- Each step of the branch starts with 64-bit registry positions.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- At each step of the branch, the total active balance fits the ceiling `T_plus` of its epoch.
    (ceilings : ∀ {u v} (step : Step config checks u v), tail.Contains step →
      ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤
        stakeCeilingAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat)) :
    -- Sum the departure charges of the branch that exit by `high + 1`.
    ((tail.departureCharges.filter fun charge => charge.epoch ≤ high + 1).map (·.amount)).sum +
      -- Add the partial payments of all keys over the events.
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum ≤
          -- The total is at most the departure budget plus the due partial withdrawals.
          departureBudgetAtWith (config := config) gloas x high +
            duePartialWithdrawals x (driftHorizon x high) := by
  have bound := run_joint_departures_high_scalar x high electra tail gloas flag within indexable
    replayed endpoint ceilings
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config x high = 0 := by simp [preElectraEpochs, notBefore]
  have from_ (start : Nat) : high + 2 - max (getCurrentEpoch x.state).toNat start ≤
      driftHorizon x high + 2 - (start - (getCurrentEpoch x.state).toNat) := by
    unfold driftHorizon
    omega
  have exitTerm := Nat.mul_le_mul_right
    (exitCapFor preset config gloas
      (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)))
    (from_ (exitQueueStart x))
  have consolidationTerm := Nat.mul_le_mul_right
    (consolidationFlowAtWith (config := config) gloas x high 0)
    (from_ (consolidationQueueStart x))
  simp only [departureBudgetAtWith, departureBudgetWith, zero, lt_self_iff_false, ↓reduceIte]
  simp only [consolidationFlowAtWith, consolidationFlowWith, zero, Nat.lt_irrefl,
    ↓reduceIte] at bound consolidationTerm
  simp only [stakeCeilingAtWith] at bound exitTerm consolidationTerm ⊢
  simp only [zero] at bound exitTerm consolidationTerm
  omega
/-- Departure charges and partial payments of a branch from Electra fit the departure budget. -/
private theorem run_joint_departures_budget_of_ceiling {g x y : ForkedBeaconState preset}
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The flag `gloas` must be set if the branch reaches Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The run meets the guard of PQ.
    (pq : PqGuard shared tail) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x) (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at each earlier state of the branch.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → Run config checks u y →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- Sum the departure charges of the branch that exit by `high + 1`.
    ((tail.departureCharges.filter fun charge => charge.epoch ≤ high + 1).map (·.amount)).sum +
      -- Add the partial payments of all keys over the events.
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum ≤
          -- The total is at most the departure budget plus the due partial withdrawals.
          departureBudgetAtWith (config := config) gloas x high +
            duePartialWithdrawals x (driftHorizon x high) :=
  run_joint_departures_high_budget x high electra tail gloas flag pq.1
    (run_steps_indexable shared genesis tail) replayed endpoint
    (fun step member _ read => stepTotal_le_ceilingOn shared genesis tail electra gloas flag high
      endpoint guard maxAligned unit others floor step member pq read)
theorem stopped_charges_le_run {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (stops : (i : Nat) → Stop tail i)
    (carrier : Finset Nat) (charge : Nat → Nat) (cutoff : Nat)
    (selected : ∀ i ∈ carrier, ∃ c, (stops i).charge = some c ∧
      charge i = c.amount ∧ c.epoch ≤ cutoff) :
    (∑ i ∈ carrier, charge i) ≤
      ((tail.departureCharges.filter fun c => c.epoch ≤ cutoff).map (·.amount)).sum := by
  by_cases empty : carrier = ∅
  · simp [empty]
  obtain ⟨seed, seedMember⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have position (i : Nat) (member : i ∈ carrier) :
      ∃ j : Fin tail.departureCharges.length,
        tail.departureCharges[j].index = i ∧
        tail.departureCharges[j].amount = charge i ∧
        tail.departureCharges[j].epoch ≤ cutoff := by
    obtain ⟨c, chosen, amount, before⟩ := selected i member
    have actual := (stops i).selected
    rw [chosen] at actual
    obtain ⟨j, inside, atIndex⟩ := List.getElem_of_mem actual.1
    refine ⟨⟨j, inside⟩, ?_⟩
    change tail.departureCharges[j].index = i ∧
      tail.departureCharges[j].amount = charge i ∧ tail.departureCharges[j].epoch ≤ cutoff
    rw [atIndex]
    exact ⟨actual.2.1, amount.symm, before⟩
  choose pick paired using position
  let injection (i : Nat) : Fin tail.departureCharges.length :=
    if member : i ∈ carrier then pick i member else pick seed seedMember
  have bound := Finset.sum_le_sum_of_injOn
    (s := carrier) (t := Finset.univ) injection
    (f := charge)
    (g := fun j : Fin tail.departureCharges.length =>
      if tail.departureCharges[j].epoch ≤ cutoff then tail.departureCharges[j].amount else 0)
    (by
      intro i hi j hj same
      have left := (paired i hi).1
      have right := (paired j hj).1
      have hi' : i ∈ carrier := hi
      have hj' : j ∈ carrier := hj
      simp only [injection, dite_eq_left hi', dite_eq_left hj'] at same
      rw [same] at left
      exact left.symm.trans right)
    (by simp)
    (by
      intro i member
      simp only [injection, dite_eq_left member, (paired i member).2.2, ↓reduceIte,
        (paired i member).2.1]
      exact Nat.le_refl _)
    (fun _ _ _ => Nat.zero_le _)
  have sums : (∑ j : Fin tail.departureCharges.length,
      if tail.departureCharges[j].epoch ≤ cutoff then tail.departureCharges[j].amount else 0) =
      ((tail.departureCharges.filter fun c => c.epoch ≤ cutoff).map (·.amount)).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (fun j : Fin tail.departureCharges.length =>
      if tail.departureCharges[j.val].epoch ≤ cutoff then
        tail.departureCharges[j.val].amount else 0)).sum = _
    rw [List.ofFn_getElem_eq_map tail.departureCharges
      (fun c => if c.epoch ≤ cutoff then c.amount else 0)]
    exact Base.sum_map_ite_eq_sum_filter _ _ tail.departureCharges
  exact bound.trans_eq sums
private theorem Stop.charge_endpoint {x y : ForkedBeaconState preset}
    {tail : Run config checks x y} {i : Nat} (stop : Stop tail i)
    {c : DepartureCharge} (selected : stop.charge = some c) (within : PqUncrossed x.fork y.fork) :
    ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch.toNat = c.epoch := by
  have actual := stop.selected
  rw [selected] at actual
  obtain ⟨next, step, rest, _, _, v, w, _, found, _, assigned, epoch⟩ := actual.2.2.2
  have restWithin := (within_pq_split (fork_le_of_chainSteps (stop.pre.snoc step).chainSteps)
    (fork_le_of_chainSteps rest.chainSteps) within).2
  obtain ⟨last, lastFound, kept⟩ := (rest.registryLifecycle restWithin).validators i w found
  exact ⟨last, lastFound, by rw [kept.exitEpoch assigned]; exact epoch⟩
/-- The charge selected at a stop has an epoch at most a cutoff on the final exit.

The run must not cross into PQ.

Its upgrade lowers to the fork epoch the exit of an unregistered key that exits later.

So the final exit can fall below the charged epoch. -/
theorem Stop.charge_cutoff {x y : ForkedBeaconState preset}
    {tail : Run config checks x y} {i : Nat} (stop : Stop tail i)
    {c : DepartureCharge} (selected : stop.charge = some c) (within : PqUncrossed x.fork y.fork)
    (cutoff : Nat)
    (endpoint : ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch.toNat ≤ cutoff) :
    c.epoch ≤ cutoff := by
  obtain ⟨w, found, epoch⟩ := stop.charge_endpoint selected within
  obtain ⟨v, read, before⟩ := endpoint
  have same := Option.some.inj (found.symm.trans read)
  subst v
  omega
/-- A key active at the start and inactive at the end of a run exits by the final epoch.

It holds at every fork: the upgrade to PQ keeps each activation epoch. -/
theorem initial_active_exit_cutoff {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    {i : Nat} {v w : Validator}
    (initial : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (final : y.state.validators.data[i]? = some w)
    (inactive : isActiveValidator w (getCurrentEpoch y.state) = false) :
    w.exitEpoch.toNat ≤ (getCurrentEpoch y.state).toNat := by
  obtain ⟨later, found, kept, -⟩ := tail.loweredLifecycle.validators i v initial
  have same := Option.some.inj (found.symm.trans final)
  subst later
  have chronological := currentEpoch_le_of_chainSteps tail.chainSteps
  have activation : w.activationEpoch ≤ getCurrentEpoch y.state := by
    rw [kept (Consensus.Internal.assigned_of_active active)]
    exact UInt64.le_trans (activationLe_of_active active) chronological
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at inactive
  rcases inactive with before | after
  · exact False.elim (before activation)
  · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp after)
/-- The charge of a key active at `x` and not active at `y` exits by the epoch of `y`. -/
theorem Stop.inactive_charge_cutoff {x y : ForkedBeaconState preset}
    -- The stop `stop` of the key `i` in the branch `tail`.
    {tail : Run config checks x y} {i : Nat} (stop : Stop tail i)
    -- The stop holds the charge `c`.
    {c : DepartureCharge} (selected : stop.charge = some c) (within : PqUncrossed x.fork y.fork)
    -- The key is active at `x`.
    (initial : ∃ v, x.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The key is not active at `y`.
    (inactive : (y.state.validators.data[i]?).any
      (fun w => isActiveValidator w (getCurrentEpoch y.state)) = false) :
    -- The charge exits at or before the epoch of `y`.
    c.epoch ≤ (getCurrentEpoch y.state).toNat := by
  obtain ⟨v, before, active⟩ := initial
  obtain ⟨w, found, _⟩ := stop.charge_endpoint selected within
  have noActive : isActiveValidator w (getCurrentEpoch y.state) = false := by
    simpa only [found, Option.any_some] using inactive
  exact stop.charge_cutoff selected within _ ⟨w, found,
    initial_active_exit_cutoff tail before active found noActive⟩
/-- A prefix of the events per key debits no more partials than the whole branch.

It holds at every fork, on a run that does not cross the upgrade to PQ. -/
theorem stopped_partial_occurrences_any_fork {g x y : ForkedBeaconState preset}
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    -- The branch `tail` goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The run does not cross the upgrade to PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- A set `carrier` of keys, and a list `parts i` of events for each key `i`.
    (carrier : Finset Nat) (parts : Nat → List (BalanceEvent preset))
    -- Each key of the carrier has a position in the registry at `x`.
    (indices : ∀ i ∈ carrier, i < x.state.validators.data.size)
    -- The events of each key form a prefix of the events of the branch.
    (prefixes : ∀ i ∈ carrier, parts i <+: events) :
    -- Over the carrier, the partial debits of each key on its events fit those of the branch.
    (∑ i ∈ carrier, ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) ≤
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum := by
  have prefixBound := prefix_resource_sum_le carrier parts events
    (fun i => floorPartialDebit (UInt64.ofNat i)) prefixes
  have subset (e : BalanceEvent preset) (member : e ∈ events) :
      carrier ⊆ Finset.range e.before.state.validators.data.size := by
    have life := (replay_event_provenance_any_fork shared tail genesis within high endEpoch
      events replayed e member).1
    intro i inside
    exact Finset.mem_range.mpr ((indices i inside).trans_le life.size_le)
  have bound : (events.map fun e => ∑ i ∈ carrier,
      floorPartialDebit (UInt64.ofNat i) e).sum ≤
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum := by
    clear prefixes prefixBound replayed
    induction events with
    | nil => simp
    | cons e events ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (Finset.sum_le_sum_of_subset (subset e (by simp)))
        (ih (fun e member => subset e (by simp [member])))
  exact prefixBound.trans bound
/-- A prefix of the events per key debits no more partials than the whole branch, before Gloas. -/
theorem stopped_partial_occurrences {g x y : ForkedBeaconState preset}
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    -- The branch `tail` goes from `x` to `y` and ends before Gloas.
    (tail : Run config checks x y) (_early : y.fork < .glamsterdam)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- A set `carrier` of keys, and a list `parts i` of events for each key `i`.
    (carrier : Finset Nat) (parts : Nat → List (BalanceEvent preset))
    -- Each key of the carrier has a position in the registry at `x`.
    (indices : ∀ i ∈ carrier, i < x.state.validators.data.size)
    -- The events of each key form a prefix of the events of the branch.
    (prefixes : ∀ i ∈ carrier, parts i <+: events) :
    -- Over the carrier, the partial debits of each key on its events fit those of the branch.
    (∑ i ∈ carrier, ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) ≤
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum :=
  stopped_partial_occurrences_any_fork shared genesis tail (.inl (Nat.lt_trans _early (by decide)))
    endEpoch replayed carrier parts indices prefixes
/-- Departure charges and partial payments of a branch from Electra fit the departure budget. -/
theorem stopped_joint_budget_of_ceilingOn {g x y : ForkedBeaconState preset}
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The flag `gloas` must be set if the branch reaches Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The run meets the guard of PQ.
    (pq : PqGuard shared tail) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x) (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at each earlier state of the branch.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → Run config checks u y →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- Each key has a stop in the branch, and `charge` is an amount per key of the set `carrier`.
    (stops : (i : Nat) → Stop tail i) (carrier : Finset Nat) (charge : Nat → Nat)
    -- The stop of each key of the carrier holds a charge of `charge i` that exits by `high + 1`.
    (selected : ∀ i ∈ carrier, ∃ c, (stops i).charge = some c ∧
      charge i = c.amount ∧ c.epoch ≤ high + 1)
    -- A total `partialTotal` of partial payments.
    (partialTotal : Nat)
    -- It is at most the partial payments of all keys over the events.
    (partialBudget : partialTotal ≤ (events.map fun e =>
      ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum) :
    -- The charges of the carrier plus `partialTotal` fit the departure budget and the due partials.
    (∑ i ∈ carrier, charge i) + partialTotal ≤
      departureBudgetAtWith (config := config) gloas x high +
        duePartialWithdrawals x (driftHorizon x high) := by
  have selectedBound := stopped_charges_le_run tail stops carrier charge (high + 1) selected
  have joint := run_joint_departures_budget_of_ceiling shared genesis tail electra gloas flag
    pq high endpoint guard maxAligned unit others floor replayed
  omega
/-- Departure charges and partial payments of a branch from Electra fit the departure budget. -/
theorem stopped_joint_budget_of_ceilingWith {g x y : ForkedBeaconState preset}
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The flag `gloas` must be set if the branch reaches Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The run meets the guard of PQ.
    (pq : PqGuard shared tail) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x) (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at states from `x` of earlier epochs.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- Each key has a stop in the branch, and `charge` is an amount per key of the set `carrier`.
    (stops : (i : Nat) → Stop tail i) (carrier : Finset Nat) (charge : Nat → Nat)
    -- The stop of each key of the carrier holds a charge of `charge i` that exits by `high + 1`.
    (selected : ∀ i ∈ carrier, ∃ c, (stops i).charge = some c ∧
      charge i = c.amount ∧ c.epoch ≤ high + 1)
    -- A total `partialTotal` of partial payments.
    (partialTotal : Nat)
    -- It is at most the partial payments of all keys over the events.
    (partialBudget : partialTotal ≤ (events.map fun e =>
      ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum) :
    -- The charges of the carrier plus `partialTotal` fit the departure budget and the due partials.
    (∑ i ∈ carrier, charge i) + partialTotal ≤
      departureBudgetAtWith (config := config) gloas x high +
        duePartialWithdrawals x (driftHorizon x high) :=
  stopped_joint_budget_of_ceilingOn shared genesis tail electra gloas flag pq high endpoint
    guard maxAligned unit others (fun path _ => floor path) replayed stops carrier charge selected
    partialTotal partialBudget
/-- Departure charges and partial payments from Electra to before Gloas fit the departure budget. -/
theorem stopped_joint_budget_of_ceiling {g x y : ForkedBeaconState preset}
    -- A run `shared` from a genesis state `g` built from deposits reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The branch ends before Gloas.
    (early : y.fork < .glamsterdam) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1` holds at `x`.
    (guard : aprioriGuardAt config x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first window epoch is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAt config x high 0)
    -- Credits besides rewards and sync, on runs from `x` by `high + 1`, fit the allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      u.fork < .glamsterdam → (getCurrentEpoch u.state).toNat ≤ high + 1 → ∀ found,
        head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowance preset config (referenceCount x) (scheduledActivationCount x)
            (unassignedPreStake x) (fundingCarry x) (exitedSlashableCount x)
            (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance at states from `x` of earlier epochs.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → u.fork < .glamsterdam →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAt config x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The steps of the branch that start by epoch `high + 1` replay to `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- Each key has a stop in the branch, and `charge` is an amount per key of the set `carrier`.
    (stops : (i : Nat) → Stop tail i) (carrier : Finset Nat) (charge : Nat → Nat)
    -- The stop of each key of the carrier holds a charge of `charge i` that exits by `high + 1`.
    (selected : ∀ i ∈ carrier, ∃ c, (stops i).charge = some c ∧
      charge i = c.amount ∧ c.epoch ≤ high + 1)
    -- A total `partialTotal` of partial payments.
    (partialTotal : Nat)
    -- It is at most the partial payments of all keys over the events.
    (partialBudget : partialTotal ≤ (events.map fun e =>
      ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum) :
    -- The charges of the carrier plus `partialTotal` fit the departure budget and the due partials.
    (∑ i ∈ carrier, charge i) + partialTotal ≤ departureBudgetAt (config := config) x high +
        duePartialWithdrawals x (driftHorizon x high) := by
  exact stopped_joint_budget_of_ceilingWith shared genesis tail electra false (fun _ => early)
    (.of_lt_pq (Nat.lt_trans early (by decide))) high endpoint guard maxAligned unit
    (fun head headFork _ => others head (headFork rfl))
    (fun path pathFork => floor path (pathFork rfl)) replayed stops carrier charge selected
    partialTotal partialBudget
/-- A key whose exit becomes assigned over a run has a charge selected at its stop.

It holds at every fork: the upgrade to PQ is part of a step, which charges the exits it assigns.
-/
theorem Stop.charge_of_new_exit {x y : ForkedBeaconState preset}
    {tail : Run config checks x y} {i : Nat} (stop : Stop tail i)
    {v w : Validator} (initial : x.state.validators.data[i]? = some v)
    (final : y.state.validators.data[i]? = some w)
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH) (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ c, stop.charge = some c ∧ c.amount = effectiveAt stop.state i := by
  obtain ⟨actual, member, index⟩ :=
    tail.departure_charged_of_assigned i v w initial final unset assigned
  cases chosen : stop.charge with
  | none =>
    have absent := stop.selected
    rw [chosen] at absent
    exact False.elim (absent.2 actual member index)
  | some c =>
    have selected := stop.selected
    rw [chosen] at selected
    exact ⟨c, rfl, selected.2.2.1⟩
/-- Indices active at `x` number at most the reference count, at every fork.

The keys at `x` must be distinct, and the registry at `x` must have 64-bit positions. -/
theorem initial_active_carrier_card_le_any_fork
    {x : ForkedBeaconState preset} (carrier : Finset Nat)
    (unique : PubkeysDistinct x.state) (indexable : x.state.RegistryIndexable)
    (active : ∀ i ∈ carrier, ∃ v, x.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true) :
    carrier.card ≤ referenceCount x := by
  let key : Nat → BLSPubkey := keyAt x.state
  apply Finset.card_le_card_of_injOn key
  · intro i member
    obtain ⟨v, found, enabled⟩ := active i member
    apply (mem_keysAt_epoch_of_indexable indexable _ _).mpr
    exact ⟨i, v, found, by simp [key, keyAt, found], enabled⟩
  · intro i hi j hj same
    obtain ⟨v, found, _⟩ := active i hi
    obtain ⟨w, read, _⟩ := active j hj
    exact unique.index_eq found read (by simpa [key, keyAt, found, read] using same)
theorem initial_active_carrier_card_le
    {x : ForkedBeaconState preset} (carrier : Finset Nat)
    (unique : PubkeysDistinct x.state) (early : x.fork < .glamsterdam)
    (active : ∀ i ∈ carrier, ∃ v, x.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true) :
    carrier.card ≤ referenceCount x :=
  initial_active_carrier_card_le_any_fork carrier unique
    (BeaconState.RegistryWithinLimit.indexable (x.state.validators.size_le early)) active
theorem carrier_resource_count_le (carrier : Finset Nat) (a p : Nat → Nat)
    (band budgetA budgetP : Nat) (positive : 0 < band)
    (gap : ∀ i ∈ carrier, band < a i + p i)
    (aBound : (∑ i ∈ carrier, a i) ≤ budgetA)
    (pBound : (∑ i ∈ carrier, p i) ≤ budgetP) :
    carrier.card ≤ (budgetA + budgetP) / band := by
  apply (Nat.le_div_iff_mul_le positive).mpr
  calc
    carrier.card * band = ∑ _i ∈ carrier, band := by simp
    _ ≤ ∑ i ∈ carrier, (a i + p i) :=
      Finset.sum_le_sum fun i member => Nat.le_of_lt (gap i member)
    _ = (∑ i ∈ carrier, a i) + ∑ i ∈ carrier, p i := Finset.sum_add_distrib
    _ ≤ budgetA + budgetP := Nat.add_le_add aBound pBound
/-- Carrier keys number at most the losses over the band plus the validators paid. -/
theorem carrier_sweep_count_le (carrier : Finset Nat) (a p : Nat → Nat)
    (band budgetA : Nat) (paid : Finset ValidatorIndex) (positive : 0 < band)
    (numeric : ∀ i ∈ carrier, (UInt64.ofNat i).toNat = i)
    (gap : ∀ i ∈ carrier, band < a i + p i)
    (aBound : (∑ i ∈ carrier, a i) ≤ budgetA)
    (covered : ∀ i ∈ carrier, 0 < p i → UInt64.ofNat i ∈ paid) :
    carrier.card ≤ budgetA / band + paid.card := by
  let quiet := carrier.filter (fun i => p i = 0)
  let hit := carrier.filter (fun i => p i ≠ 0)
  have split : carrier.card ≤ quiet.card + hit.card :=
    (Finset.card_le_card fun i member => by
      by_cases zero : p i = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member, zero⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, zero⟩)).trans
      (Finset.card_union_le _ _)
  have quietCard : quiet.card ≤ budgetA / band := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    calc
      quiet.card * band = ∑ _i ∈ quiet, band := by simp
      _ ≤ ∑ i ∈ quiet, a i := Finset.sum_le_sum fun i member => by
        obtain ⟨inCarrier, zero⟩ := Finset.mem_filter.mp member
        have := gap i inCarrier
        omega
      _ ≤ ∑ i ∈ carrier, a i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ budgetA := aBound
  have hitCard : hit.card ≤ paid.card := by
    apply Finset.card_le_card_of_injOn UInt64.ofNat
    · intro i member
      obtain ⟨inCarrier, nonzero⟩ := Finset.mem_filter.mp member
      exact covered i inCarrier (Nat.pos_of_ne_zero nonzero)
    · intro i hi j hj same
      have eqNat := congrArg UInt64.toNat same
      simpa only [numeric i (Finset.mem_filter.mp hi).1,
        numeric j (Finset.mem_filter.mp hj).1] using eqNat
  omega
/-- The source rounds of selected allocations fit the rounding budget of the Gloas flag `gloas`. -/
private theorem ReservedReplay.selected_source_round_bound {gloas : Bool}
    {tagged : List (TaggedEntry × Payment preset)}
    {tail : Run config checks x y}
    -- A round ledger `ledger` of the branch `tail`, with the budgets of the flag `gloas`.
    (ledger : RoundLedgerWith (config := config) (checks := checks) gloas tail high)
    -- A reserved replay gives one increment of rounding to each key that drops before its stop.
    (history : ReservedReplay (config := config) (checks := checks) x high
      (fun i => if i ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
      start startEpoch finish finishEpoch eventPosition paymentPosition callPosition
      events queue final tagged allocations calls before after)
    -- A choice `select` of tagged payments and their allocations.
    (select : (TaggedEntry × Payment preset) × OwnedRelease → Bool) :
    -- The replay pairs each tagged payment with one allocation.
    tagged.length = allocations.length ∧
      -- The source rounds of the selected allocations fit the rounding budget.
      (((tagged.zip allocations).filter select).map fun pair => pair.2.sourceRound).sum ≤
        roundingBudgetWith (config := config) gloas x high := by
  have bound := history.selected_round_sum_le ledger.sourceFalling
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat select
  exact ⟨bound.1, bound.2.trans ledger.sourceRoundBound⟩
/-- The source rounds of the fresh allocations fit the rounding budget of the Gloas flag `gloas`. -/
theorem ReservedReplay.fresh_source_round_boundWith {gloas : Bool}
    {tagged : List (TaggedEntry × Payment preset)}
    {tail : Run config checks x y}
    -- A round ledger `ledger` of the branch `tail`, with the budgets of the flag `gloas`.
    (ledger : RoundLedgerWith (config := config) (checks := checks) gloas tail high)
    -- A reserved replay gives one increment of rounding to each key that drops before its stop.
    (history : ReservedReplay (config := config) (checks := checks) x high
      (fun i => if i ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
      -- It runs from `x` to `y`, each at its epoch, from the first event, payment and call.
      x (getCurrentEpoch x.state) y (getCurrentEpoch y.state) 0 0 0
      events queue final tagged allocations calls before after)
    -- A list `freshAllocations` of allocations.
    (freshAllocations : List OwnedRelease)
    -- They are the allocations paired with entries that joined the queue inside the window.
    (projection : freshAllocations = ((tagged.zip allocations).filter fun pair =>
      pair.1.1.tag.isFresh).map Prod.snd) :
    -- Their source rounds fit the rounding budget.
    (freshAllocations.map (·.sourceRound)).sum ≤
      roundingBudgetWith (config := config) gloas x high := by
  rw [projection, List.map_map]
  exact (history.selected_source_round_bound ledger
    (fun pair => pair.1.1.tag.isFresh)).2
/-- The source rounds of the fresh allocations fit the rounding budget without Gloas. -/
theorem ReservedReplay.fresh_source_round_bound
    {tagged : List (TaggedEntry × Payment preset)}
    {tail : Run config checks x y}
    -- A round ledger `ledger` of the branch `tail`, with the budgets read without Gloas.
    (ledger : RoundLedger (config := config) (checks := checks) tail high)
    -- A reserved replay gives one increment of rounding to each key that drops before its stop.
    (history : ReservedReplay (config := config) (checks := checks) x high
      (fun i => if i ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
      -- It runs from `x` to `y`, each at its epoch, from the first event, payment and call.
      x (getCurrentEpoch x.state) y (getCurrentEpoch y.state) 0 0 0
      events queue final tagged allocations calls before after)
    -- A list `freshAllocations` of allocations.
    (freshAllocations : List OwnedRelease)
    -- They are the allocations paired with entries that joined the queue inside the window.
    (projection : freshAllocations = ((tagged.zip allocations).filter fun pair =>
      pair.1.1.tag.isFresh).map Prod.snd) :
    -- Their source rounds fit the rounding budget.
    (freshAllocations.map (·.sourceRound)).sum ≤ roundingBudget (config := config) x high :=
  history.fresh_source_round_boundWith ledger freshAllocations projection
/-- The baselines of the fresh allocations fit their tagged amounts and source rounds. -/
theorem ReservedReplay.fresh_baseline_sum_le
    -- The tagged payments: each a tagged queue entry with the payment it makes.
    {tagged : List (TaggedEntry × Payment preset)}
    -- A reserved replay `history` with the rounding `rounding` pairs `tagged` with `allocations`.
    (history : ReservedReplay (config := config) (checks := checks) x high rounding
      start startEpoch finish finishEpoch eventPosition paymentPosition callPosition
      events queue final tagged allocations calls before after) :
    -- Keep the pairs whose entry joined the queue inside the window.
    let fresh := (tagged.zip allocations).filter fun pair =>
      pair.1.1.tag.isFresh
    -- The baselines of their allocations sum to at most the amounts of their tags.
    (fresh.map fun pair => pair.2.baseline).sum ≤
      (fresh.map fun pair => pair.1.1.amount).sum +
        -- The bound adds the source rounds of their allocations.
        (fresh.map fun pair => pair.2.sourceRound).sum := by
  dsimp only
  rw [← List.sum_map_add]
  apply List.sum_le_sum
  intro pair member
  have paired := List.forall₂_zip history.paired_baselines (List.mem_filter.mp member).1
  have selected := (List.mem_filter.mp member).2
  cases tagEq : pair.1.1.tag <;> simp_all

end RunContracts

end

end EthLib.Consensus.DirectSafety.Apriori.Internal
