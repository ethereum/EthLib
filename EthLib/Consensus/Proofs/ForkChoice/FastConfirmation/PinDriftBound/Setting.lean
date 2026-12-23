module

import EthLib.Consensus.Proofs.Transition.InactivityLeakBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.LookaheadActive
import Mathlib.Data.Nat.ModEq
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
import Mathlib.Algebra.Order.Floor.Div
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.SeatDebits

/-! The setting and costs for the pin reserve. -/

@[expose] public section

namespace EthLib.Consensus.Models.Network
namespace PinDrift

open Base Uint64 Models DirectSafety
open DirectSafety.Apriori.Internal (recordBalance_single)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

namespace Internal

/-- The gain budget separates compounding flows from the cap charge for new keys. -/
theorem creditGain_split (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).creditGain =
      (pinTerms config state ancestor finalizedState).creditLow +
        (pinTerms config state ancestor finalizedState).creditCap := rfl

/-- The branch exit charge sums the stake and rise of keys that start exiting after the split. -/
theorem exitedR_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).exitedR =
      ∑ i ∈ (pinTerms config state ancestor finalizedState).positions with
        (pinTerms config state ancestor finalizedState).exitedRB i = true,
        (balanceAt state i + (pinTerms config state ancestor finalizedState).rise i) := rfl

/-- The branch slashing count is the slashing units of each key slashed on this branch.

Those are the keys slashed on this branch after the finalized epoch. -/
theorem slashedR_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).slashedR =
      (pinTerms config state ancestor finalizedState).slashUnits *
        ((pinTerms config state ancestor finalizedState).positions.filter fun i =>
          (pinTerms config state ancestor finalizedState).slashedRB i = true).card := rfl

/-- The pin's slashing units are those of its fork. -/
theorem slashUnits_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).slashUnits =
      PinTerms.slashUnitsAt preset fork := rfl

/-- The pin's slashing penalty is the largest initial slashing penalty of its fork. -/
theorem slashPenalty_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).slashPenalty =
      PinTerms.slashPenaltyAt preset fork := rfl

/-- The pin's deposit recipients per epoch, at its fork.

From Electra, an epoch pass applies at most `MAX_PENDING_DEPOSITS_PER_EPOCH` deposits.

Before, each block applies at most `MAX_DEPOSITS`. -/
theorem depositRecipients_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).depositRecipients =
      if .pectra ≤ fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
      else preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat := rfl

/-- From Electra, the pin's deposit recipients per epoch are the deposits of one epoch pass. -/
theorem depositRecipients_of_electra (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) (electra : .pectra ≤ fork) :
    (pinTerms config state ancestor finalizedState).depositRecipients =
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  rw [depositRecipients_eq, ite_eq_left electra]

/-- The queue budget separates deposits from exits and consolidations. -/
theorem queues_split (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).queues =
      (pinTerms config state ancestor finalizedState).queueDep +
        (pinTerms config state ancestor finalizedState).queueExit := rfl

/-- Each queued exit is charged a rounding band and gains at the largest rate. -/
theorem queueRise_unfold (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).queueRise =
      if (pinTerms config state ancestor finalizedState).tight then 0 else
        3 * (pinTerms config state ancestor finalizedState).queueKeys *
          (preset.upwardBand + (pinTerms config state ancestor finalizedState).depth *
            (pinTerms config state ancestor finalizedState).gainRateMax) := rfl

/-- The exit count divides churn by the minimum charge and allows for ends, low and new keys. -/
theorem queueKeys_unfold (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).queueKeys =
      (pinTerms config state ancestor finalizedState).queueWindow /
          (pinTerms config state ancestor finalizedState).exitFloor + 2 +
        (pinTerms config state ancestor finalizedState).lowKeys +
        (pinTerms config state ancestor finalizedState).newKeySeats := rfl

/-- A key's fall is its effective balance less its floor within the delay, and all of it beyond. -/
theorem fall_eq (config : Config) (state ancestor finalizedState : BeaconState preset fork)
    (i : ℕ) :
    (pinTerms config state ancestor finalizedState).fall i =
      if (getCurrentEpoch state).toNat + 2 - (getCurrentEpoch finalizedState).toNat ≤
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat then
        balanceAt state i - (pinTerms config state ancestor finalizedState).floorC i
      else balanceAt state i := rfl

/-- The lower bound subtracts losses from the least starting balance, capped at activation. -/
theorem lowEB_unfold (config : Config)
    -- The call's state, the state of its target block and that block's finalized state.
    (state ancestor finalizedState : BeaconState preset fork)
    -- A registry position.
    (i : ℕ) :
    -- The lower bound of the key's effective balance on another branch is as follows.
    (pinTerms config state ancestor finalizedState).lowEB i =
      -- Take the least of its effective balances, here and finalized, and its finalized balance.
      min (min (min (balanceAt state i) (balanceAt finalizedState i))
            (((finalizedState.balances.data[i]?).map (·.toNat)).getD 0) -
          -- Subtract its due partial withdrawals.
          (pinTerms config state ancestor finalizedState).partialsDue i)
        -- Cap the result at the activation balance.
        preset.MIN_ACTIVATION_BALANCE.toNat -
        -- Subtract its drop.
        (pinTerms config state ancestor finalizedState).drop i := rfl

/-- A finalized key's starting balance is its actual balance at that state, capped. -/
theorem base0_of_found (config : Config) (pulled anc fin : BeaconState preset fork)
    {i : ℕ} {val : Validator} (initial : fin.validators.data[i]? = some val) :
    (pinTerms config pulled anc fin).base0 i =
      min (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i)
        (maxEffectiveBalanceAtFork preset fork val).toNat := by
  simp only [pinTerms, PinTerms.capAt, initial, Option.map_some, Option.getD_some]
  rfl

/-- The loss bound for a finalized key includes its starting shortfall and leak. -/
theorem drop_of_found (config : Config)
    -- The pulled state, the state of its target block and that block's finalized state.
    (pulled anc fin : BeaconState preset fork)
    -- A registry position and a validator.
    {i : ℕ} {val : Validator}
    -- The finalized state holds that validator at the position.
    (initial : fin.validators.data[i]? = some val) :
    -- The drop of the key is the sum of three terms.
    (pinTerms config pulled anc fin).drop i =
      -- The first term is one more than the leak at its finalized shortfall plus an increment.
      ((pinTerms config pulled anc fin).leakAt
          (effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i -
            actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i +
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) i + 1) +
        -- The second term has a factor for each epoch from `fin` to R's next.
        ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
          -- Each factor is one more than the leak at its start plus an increment.
          ((pinTerms config pulled anc fin).leakAt
            ((pinTerms config pulled anc fin).base0 i +
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) i + 1) +
        -- The third term is the downward band and one increment.
        preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  simp only [pinTerms, PinTerms.capAt, initial, Option.map_some, Option.getD_some]
  rfl

/-- The low-balance count includes every key marked below the new-key floor. -/
theorem lowKeys_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).lowKeys =
      ((pinTerms config state ancestor finalizedState).positions.filter fun i =>
        (pinTerms config state ancestor finalizedState).lowB i = true).card := rfl

end Internal

/-! ## The setting of the pin -/

/-- The setting of the pin's drift bound for one call.

It is stated from Altair, at every fork before PQ.

From Gloas it asks that the finalized registry leave room for the window's deposits.

The call's own-epoch runs are left out. -/
structure Setting (config : Config) (checks : SignatureChecks) (g : ForkedBeaconState preset)
    (split fin pulled anc counted : BeaconState preset fork) (V : Finset ValidatorIndex) :
    Prop where
  genesis : Genesis config checks g
  toFin : Nonempty (Run config checks g ⟨fork, fin⟩)
  fromFin : Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
  toPulled : Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
  toCounted : Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
  altair : .altair ≤ fork
  -- Before PQ: the drift chain reads sync committees and BLS keys.
  beforePq : fork < .pq
  -- An assumption from Gloas: the finalized registry has room for a full deposit pass each epoch.
  --
  -- With those keys it stays within `2^40` through the epoch after the call.
  room : .glamsterdam ≤ fork → fin.validators.data.size +
    preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      ((getCurrentEpoch pulled).toNat + 1 - (getCurrentEpoch fin).toNat) ≤ 2 ^ 40
  bands : preset.IncrementWithinUpwardBand
  caps : CapOrder preset
  window : preset.SeedLookaheadAtLeastThree
  parameters : DirectSafety.Parameters preset
  aligned : MaxEffectiveBalancesAligned preset
  twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat
  shallow : (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  pulledTotal : ∃ t, getTotalActiveBalance pulled = .ok t
  facts : PinPresetFacts preset
  guard : pinGuardAt config ⟨fork, fin⟩ (getCurrentEpoch pulled).toNat
  finalized : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split
  later : getCurrentEpoch pulled ≤ getCurrentEpoch counted
  near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1
  voting : ∀ v ∈ V, v ∈ activeVoters pulled ∧ (slashedFlagAt counted v.toNat).getD false = false

/-- Each position of the registry of the finalized state fits a 64-bit index. -/
theorem Setting.finIndexable {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) : fin.RegistryIndexable := by
  obtain ⟨toFin⟩ := h.toFin
  exact (run_justified_separated toFin h.genesis).1.registryIndexable

/-- Each position of the registry of the split state fits a 64-bit index. -/
theorem Setting.splitIndexable {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) : split.RegistryIndexable := by
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  exact (run_justified_separated (toFin.append fromFin) h.genesis).1.registryIndexable

/-- Each position of the registry of the pulled state fits a 64-bit index. -/
theorem Setting.pulledIndexable {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) : pulled.RegistryIndexable := by
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨toPulled⟩ := h.toPulled
  exact (run_justified_separated ((toFin.append fromFin).append toPulled)
    h.genesis).1.registryIndexable

/-- Each position of the registry of the counted state fits a 64-bit index. -/
theorem Setting.countedIndexable {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) : counted.RegistryIndexable := by
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨toCounted⟩ := h.toCounted
  exact (run_justified_separated ((toFin.append fromFin).append toCounted)
    h.genesis).1.registryIndexable

/-- Each state reached from the finalized state has 64-bit registry positions. -/
theorem Setting.indexable_of_fin {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) {m : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, fin⟩ m) : m.state.RegistryIndexable := by
  obtain ⟨toFin⟩ := h.toFin
  exact (run_justified_separated (toFin.append run) h.genesis).1.registryIndexable

namespace Internal

/-- The call's epoch is at or after the split's, since a run leads from one to the other. -/
theorem Setting.called {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) :
    getCurrentEpoch split ≤ getCurrentEpoch pulled := by
  obtain ⟨toPulled⟩ := h.toPulled
  exact currentEpoch_le_of_chainSteps toPulled.chainSteps

/-- The withdrawal delay is positive, since it is at least the two epochs past the finalized one. -/
theorem Setting.delay {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) :
    0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨toPulled⟩ := h.toPulled
  have order : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (fromFin.append toPulled).chainSteps)
  have := h.shallow
  omega

section
variable {g : ForkedBeaconState preset} {split fin pulled anc counted : BeaconState preset fork}
  {V : Finset ValidatorIndex}

/-- From Gloas, a state of a run from the finalized state within the window has at most `2^40` keys.

From Gloas the run stays at the fork of the setting.

Each epoch adds at most one epoch of pending deposits to the registry.

The setting's room covers that growth over the window. -/
theorem Setting.small (h : Setting config checks g split fin pulled anc counted V)
    {m : ForkedBeaconState preset} (toM : Run config checks ⟨fork, fin⟩ m)
    (back : .glamsterdam ≤ m.fork → m.fork ≤ fork)
    (inside : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1) :
    .glamsterdam ≤ m.fork → m.state.validators.data.size ≤ 2 ^ 40 := by
  intro gloas
  have kept := back gloas
  have gloasFork : .glamsterdam ≤ fork := Nat.le_trans gloas kept
  obtain ⟨-, size⟩ := run_validators_size_le_of_gloas (x := ⟨fork, fin⟩) gloasFork toM kept
  have room := h.room gloasFork
  have more : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      ((getCurrentEpoch m.state).toNat - (getCurrentEpoch fin).toNat) ≤
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch pulled).toNat + 1 - (getCurrentEpoch fin).toNat) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only at size
  omega

/-- In the pin's setting, the total at a state of a run from the finalized state is near R's.

From Gloas the state stays at the fork of the setting, and it is at most one epoch past R's.

Both totals read successfully.

Then twice R's total is at most three times the state's.

Twice the state's total is also at most three times R's. -/
theorem total_band_of_setting (h : Setting config checks g split fin pulled anc counted V)
    {m : ForkedBeaconState preset} (toM : Run config checks ⟨fork, fin⟩ m)
    (back : .glamsterdam ≤ m.fork → m.fork ≤ fork)
    (inside : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {total T : Gwei} (totalOk : getTotalActiveBalance m.state = .ok total)
    (pulledOk : getTotalActiveBalance pulled = .ok T) :
    2 * T.toNat ≤ 3 * total.toNat ∧ 2 * total.toNat ≤ 3 * T.toNat := by
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨toPulled⟩ := h.toPulled
  have toP := fromFin.append toPulled
  have guard := h.guard
  have mFlag : fork < .glamsterdam → m.fork < .glamsterdam := fun early =>
    Nat.lt_of_not_le fun gloas => absurd (Nat.lt_of_le_of_lt (back gloas) early)
      (Nat.not_lt_of_le gloas)
  have mSmall := Setting.small h toM back inside
  have mPq : DirectSafety.Apriori.Internal.PqGuard shared toM :=
    .of_lt_pq (if gloas : .glamsterdam ≤ m.fork then Nat.lt_of_le_of_lt (back gloas) h.beforePq
      else Nat.lt_trans (Nat.lt_of_not_le gloas) (by decide))
  have pPq : DirectSafety.Apriori.Internal.PqGuard shared toP := .of_lt_pq h.beforePq
  have pSmall := Setting.small h toP (fun _ => Nat.le_refl _) (Nat.le_succ _)
  exact ⟨Internal.total_band_of_guard shared h.genesis h.parameters h.caps h.aligned h.twoSlots
      guard toM mFlag mSmall mPq inside toP id pSmall pPq (Nat.le_succ _) totalOk
      pulledOk,
    Internal.total_band_of_guard shared h.genesis h.parameters h.caps h.aligned h.twoSlots
      guard toP id pSmall pPq (Nat.le_succ _) toM mFlag mSmall mPq inside pulledOk
      totalOk⟩

end

/-! ## Flows of the two branches -/

/-- The consolidation credits to the key over the replayed events of a run.

The bound sums the consolidation credits over the target keys. -/
def consAmt (events : List (BalanceEvent preset)) (v : ℕ) : ℕ :=
  ((events.filter (·.source = .consolidations)).map (Internal.keyCredit v)).sum

/-! ### The C-side credits of a key, read from the run

The run itself supplies the credits and the balance rise after an exit.

A block step's `.rewards` events are its proposer's credits.

A slot step's `.rewards` events are the epoch's flag rewards.

So a slot step counts only the sources named below.

Sync rewards are accounted for with the committee seats. -/

/-- Proposer and due-consolidation credits to the key on C's branch since the split.

The reserve counts one rounding band per credited key.

The reserve counts consolidation bands separately. -/
def propC {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  (Internal.creditScan (fun s => decide (s = .rewards ∨ s = .consolidations))
    (fun s => decide (s = .consolidations)) v high tail)

/-- Proposer credits to the key on C's branch since the split, without the consolidation credits.

A credited stake compounds by at most a tenth.

The bounds of the terms charge an exact tenth of the keys' total, at ten times their terms.

Consolidation credits and their compounding draw on the consolidation budget instead. -/
def propN {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ => false) v high tail)

/-- The block deposits credited to the key on a run, up to the epoch after `high`.

Before Electra a block deposit credits its key at once, with no churn.

A deposit that creates the key counts too.

From Electra a block deposit only queues its amount.

So from Electra this is zero. -/
def topUpScan {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  Internal.creditScan (fun s => decide (s = .deposits)) (fun _ => false) v high tail

/-- The block deposits of the key, cut at the cap of every effective balance before Electra.

A deposit's amount has no bound before Electra.

It raises the key's effective balance by at most that cap, so the reserve charges no more.

The cut bounds only the rise of an effective balance from the run's start to its end.

A bound on actual balances needs the uncut deposits.

The cut of a run is not the sum of the cuts of its parts.

From Electra the term is zero. -/
def topUpC {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  min (Internal.topUpScan tail high v) preset.MAX_EFFECTIVE_BALANCE.toNat

/-- From Electra, a step credits no key by block deposits.

A block deposit then only adds a pending deposit, and a slot step reads no block source. -/
theorem step_topUp_of_electra {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (electra : .pectra ≤ x.fork) (v : ℕ) :
    Internal.stepCredit (fun s => decide (s = .deposits)) (fun _ => false) v step = 0 := by
  cases step with
  | slot across =>
    show ((((Step.slot (config := config) (checks := checks) across).balanceEvents.toOption.getD
      []).filter ((fun _ => false) ·.source)).map (keyCredit v)).sum = 0
    rw [List.filter_eq_nil_iff.mpr (fun a _ => by simp)]
    rfl
  | @block f s t engine signed due ok =>
    show (((Except.toOption (Step.block (config := config) (checks := checks) engine
      signed due ok).balanceEvents).getD []).filter _ |>.map _).sum = 0
    cases replayed : (Step.block engine signed due ok : Step config checks _ _).balanceEvents with
    | error => rfl
    | ok events =>
      have quiet := Internal.blockStep_unconditional electra replayed
      simp only [Except.toOption, Option.getD_some]
      refine List.sum_eq_zero fun n member => ?_
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨mem, test⟩ := List.mem_filter.mp inside
      have := quiet e mem (by simpa using test) v
      unfold keyCredit
      omega

/-- From Electra, the block deposits of a run credit no key. -/
theorem topUpScan_of_electra {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (electra : .pectra ≤ x.fork) (high v : ℕ) :
    Internal.topUpScan tail high v = 0 := by
  induction tail with
  | nil => rfl
  | @snoc m l pre step ih =>
    unfold Internal.topUpScan at ih ⊢
    rw [Internal.creditScan_snoc, ih,
      Internal.step_topUp_of_electra step
        (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)) v]
    split <;> rfl

/-- From Electra, the cut block deposits of a run are zero. -/
theorem topUpC_of_electra {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (electra : .pectra ≤ x.fork) (high v : ℕ) :
    Internal.topUpC tail high v = 0 := by
  rw [Internal.topUpC, Internal.topUpScan_of_electra tail electra, Nat.zero_min]

/-- The cut block deposits of a run are its uncut ones, or the cut is active.

In the second case they are `MAX_EFFECTIVE_BALANCE` and the run starts before Electra.

That cap bounds an effective balance at a state before Electra reached from genesis. -/
theorem topUpC_eq_or_pre {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) :
    Internal.topUpC tail high v = Internal.topUpScan tail high v ∨
      (x.fork < .pectra ∧ Internal.topUpC tail high v = preset.MAX_EFFECTIVE_BALANCE.toNat) := by
  by_cases fits : Internal.topUpScan tail high v ≤ preset.MAX_EFFECTIVE_BALANCE.toNat
  · exact .inl (Nat.min_eq_left fits)
  · refine .inr ⟨Nat.lt_of_not_le fun electra => fits ?_, Nat.min_eq_right (by omega)⟩
    rw [Internal.topUpScan_of_electra tail electra]
    exact Nat.zero_le _

/-- Proposer and deposit credits to the key on C's branch since the split.

Consolidation credits are excluded.

Before Electra, the block deposits count, cut at the cap.

A credited stake compounds by at most a tenth.

The bounds of the terms charge an exact tenth of the keys' total, at ten times their terms. -/
def credN {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  (Internal.creditScan (fun s => decide (s = .rewards)) (fun s => decide (s = .deposits)) v high
    tail) + Internal.topUpC tail high v

/-- The deposits credited to a key by events whose state before them does not hold it slashed.

A slashed key's whistleblower reward reads its effective balance at the slashing.

Of the deposits and proposer credits, only those before slashing can raise that balance.

This holds because a slashed key proposes no block. -/
def depPre (events : List (BalanceEvent preset)) (v : ℕ) : ℕ :=
  ((events.filter fun e => e.source = .deposits ∧
      ¬ (slashedFlagAt e.before.state v = some true)).map (Internal.keyCredit v)).sum

/-- A bound on the deposits that can raise a key's effective balance before its slashing.

It reads the fork where the run starts; the reserve reads it on runs within one fork.

From Electra, it is the deposits applied while the key is unslashed.

Before Electra, a deposit's amount has no bound, and the deposits can follow the slashing.

It is then the run's block deposits, cut at the cap, which bounds their rise. -/
def depPreAt {x y : ForkedBeaconState preset} (tail : Run config checks x y) (high : ℕ)
    (events : List (BalanceEvent preset)) (v : ℕ) : ℕ :=
  if .pectra ≤ x.fork then Internal.depPre events v else Internal.topUpC tail high v

/-- From Electra, the bound is the deposits applied while the key is unslashed. -/
theorem depPreAt_of_electra {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (electra : .pectra ≤ x.fork) (high : ℕ) (events : List (BalanceEvent preset)) (v : ℕ) :
    Internal.depPreAt tail high events v = Internal.depPre events v := by
  rw [Internal.depPreAt, ite_eq_left electra]

/-- Before Electra, the bound is the run's block deposits, cut at the cap. -/
theorem depPreAt_pre {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (before : x.fork < .pectra) (high : ℕ) (events : List (BalanceEvent preset)) (v : ℕ) :
    Internal.depPreAt tail high events v = Internal.topUpC tail high v := by
  unfold Internal.depPreAt
  exact ite_eq_right (fun electra => absurd before (Nat.not_lt_of_le electra))

/-- Non-attestation credits to the key on C's branch since the split.

Whistleblower and sync credits are excluded.

The credits are the proposer's, deposits applied and consolidations.

Before Electra, the block deposits count, cut at the cap.

The reserve counts one rounding band per credited key. -/
def credC {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  (Internal.creditScan (fun s => decide (s = .rewards ∨ s = .consolidations))
    (fun s => decide (s = .consolidations ∨ s = .deposits)) v high tail) +
    Internal.topUpC tail high v

/-- Whistleblower credits to the key on C's branch since the split.

A whistleblower credit lands in the block of the proposer's own slot.

The reserve counts one rounding band per credited key.

A slot step records only debits for a slashing. -/
def whistC {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  (Internal.creditScan (fun s => decide (s = .slashings)) (fun _ => false) v high tail)

/-- The sources of the due entries of X's consolidation queue that name a target in `T`.

The due entries are the ones that apply by `high + 1`.

Before Electra there is no such queue, so the list is empty. -/
def dueList (X : BeaconState preset fork) (high : ℕ) (T : Finset ValidatorIndex) : List Validator :=
  if electra : .pectra ≤ fork then
    (((X.pendingConsolidations electra).data.toList.filter fun c =>
        decide (c.targetIndex ∈ T)).filterMap fun c =>
      X.validators.data[c.sourceIndex.toNat]?).filter fun v =>
        !v.slashed && decide (v.withdrawableEpoch.toNat ≤ high + 1)
  else []

/-- The number of due entries of X's consolidation queue that name a target in `T`.

This counts the entries rather than summing their amounts. -/
def dueAt (X : BeaconState preset fork) (high : ℕ) (T : Finset ValidatorIndex) : ℕ :=
  (dueList X high T).length

/-- The debit that one balance event takes from the key at position `i`. -/
def keyDebit (i : ℕ) (e : BalanceEvent preset) : ℕ :=
  actualBalanceAt e.before i - actualBalanceAt e.after i

/-- The sync-seat movement of the key over the replayed events of one run.

It is the key's credits and debits of the sync aggregates.

They are a seat's debit, a seat's reward, and the proposer's share of it.

The caller adds it over the two runs from the split, since both branches credit and debit seats. -/
def syncF (events : List (BalanceEvent preset)) (v : ℕ) : ℕ :=
  ((events.filter (·.source = .sync)).map (Internal.keyCredit v)).sum +
    ((events.filter (·.source = .sync)).map (Internal.keyDebit v)).sum

/-- The drop of a key that R's branch slashes after the finalized epoch, in gwei.

R's initial slashing penalty and the downward band round up to the fork's slashing units.

R's slashing budget allots those increments to each such key. -/
def slashR (t : PinTerms preset) (i : ℕ) : ℕ :=
  if t.slashedRB i = true then t.slashUnits * preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0

/-- The gross credits to the key in the block steps of a run, from rewards, slashings and sync.

A block step counts the credits of its events from those sources, whatever the step takes back. -/
def grossScan (v high : ℕ) {x y : ForkedBeaconState preset} (tail : Run config checks x y) :
    ℕ :=
  (Internal.creditScan (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ =>
    false) v
    high tail)

/-- The gross credits of a run, after one more step. -/
theorem grossScan_snoc (v high : ℕ) {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (step : Step config checks m y) :
    Internal.grossScan v high (pre.snoc step) = if (getCurrentEpoch m.state).toNat ≤ high + 1 then
      Internal.grossScan v high pre + Internal.stepCredit
        (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ => false) v step
      else Internal.grossScan v high pre := by
  unfold Internal.grossScan
  exact Internal.creditScan_snoc _ _ v high pre step

private theorem grossScan_slot_pos (i high : ℕ) {x m n : ForkedBeaconState preset}
    (pre : Run config checks x m) (ok : advanceSlotAcross config checks m = .ok n)
    (pos : 0 < Internal.grossScan i high (pre.snoc (Step.slot ok))) : 0 < Internal.grossScan i high
      pre := by
  rw [Internal.grossScan_snoc] at pos
  split at pos
  · simpa [Internal.stepCredit] using pos
  · exact pos

/-- The gross credits add across consecutive runs. -/
theorem grossScan_append (v high : ℕ) {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (post : Run config checks m y) :
    Internal.grossScan v high (pre.append post) = Internal.grossScan v high pre + Internal.grossScan
      v high post := by
  unfold Internal.grossScan
  exact Internal.creditScan_append _ _ v high pre post

/-- The rounding slack of a key with any C-side credit, once for each key.

Consolidation credits count separately, with a band for each queue entry. -/
def bandC {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  -- The credits are the gross credits of its block steps, and an applied deposit.
  --
  -- A proposer reward, a whistleblower reward and a sync reward are block credits.
  --
  -- Before Electra, a block deposit is a credit too.
  if 0 < Internal.grossScan v high tail +
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v high tail) +
      Internal.topUpScan tail high v then
    -- The credit budget includes one upward rounding band per credited key.
    preset.upwardBand else 0

/-- A sum over the members of a list that pass one of two apart tests is the two sums. -/
theorem sum_filter_or {α : Type} (L : List α) (p q : α → Bool)
    (apart : ∀ a, ¬ (p a = true ∧ q a = true)) (f : α → ℕ) :
    ((L.filter fun a => p a || q a).map f).sum =
      ((L.filter p).map f).sum + ((L.filter q).map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    by_cases hp : p a = true
    · have hq : q a = false := by
        cases h : q a
        · rfl
        · exact absurd ⟨hp, h⟩ (apart a)
      simp [hp, hq, ih]; omega
    · by_cases hq : q a = true
      · simp [hp, hq, ih]; omega
      · simp [hp, hq, ih]

/-- The credits of a run that a scan reads add over two apart sets of sources.

The block sources of the scan and the slot sources are each the union of two apart sources. -/
theorem creditScan_or (blockP slotP b₁ b₂ s₁ s₂ : BalanceSource → Bool)
    (hb : ∀ s, blockP s = (b₁ s || b₂ s)) (hs : ∀ s, slotP s = (s₁ s || s₂ s))
    (apartB : ∀ s, ¬ (b₁ s = true ∧ b₂ s = true)) (apartS : ∀ s, ¬ (s₁ s = true ∧ s₂ s = true))
    (v high : ℕ) {x y : ForkedBeaconState preset} (tail : Run config checks x y) :
    (Internal.creditScan blockP slotP v high tail) =
      (Internal.creditScan b₁ s₁ v high tail) + (Internal.creditScan b₂ s₂ v high tail) := by
  obtain rfl : blockP = fun s => b₁ s || b₂ s := funext hb
  obtain rfl : slotP = fun s => s₁ s || s₂ s := funext hs
  induction tail with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have split : Internal.stepCredit (fun s => b₁ s || b₂ s) (fun s => s₁ s || s₂ s) v step =
        Internal.stepCredit b₁ s₁ v step + Internal.stepCredit b₂ s₂ v step := by
      cases step with
      | slot ok =>
        simp only [Internal.stepCredit]
        exact Internal.sum_filter_or _ (fun e : BalanceEvent preset => s₁ e.source)
          (fun e => s₂ e.source) (fun e => apartS e.source) _
      | block engine signed due ok =>
        simp only [Internal.stepCredit]
        exact Internal.sum_filter_or _ (fun e : BalanceEvent preset => b₁ e.source)
          (fun e => b₂ e.source) (fun e => apartB e.source) _
    rw [Internal.creditScan_snoc, Internal.creditScan_snoc, Internal.creditScan_snoc, split]
    split_ifs <;> omega

/-- The credits of a key on C's branch are its proposer credits and the deposits it is credited.

The block deposits enter cut at the cap. -/
theorem credN_split {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) :
    Internal.credN tail high v = Internal.propN tail high v +
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v high tail) +
      Internal.topUpC tail high v := by
  unfold Internal.credN
  rw [Internal.creditScan_or _ _ (fun s => decide (s = .rewards)) (fun _ => false)
    (fun _ => false) (fun s => decide (s = .deposits)) (fun s => by cases s <;> decide)
    (fun s => by cases s <;> decide)
    (fun s h => by simp at h) (fun s h => by simp at h) v high tail]
  rfl

/-- Adding consolidation credits completes the key's proposer and deposit credit total. -/
theorem credC_split {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) :
    Internal.credC tail high v = Internal.credN tail high v +
      (Internal.creditScan (fun s => decide (s = .consolidations))
        (fun s => decide (s = .consolidations)) v high tail) := by
  unfold Internal.credC Internal.credN
  rw [Internal.creditScan_or _ _ (fun s => decide (s = .rewards)) (fun s => decide (s =
    .consolidations))
    (fun s => decide (s = .deposits)) (fun s => decide (s = .consolidations))
    (fun s => by cases s <;> decide) (fun s => by cases s <;> decide)
    (fun s h => by simp at h; exact absurd (h.1.symm.trans h.2) (by decide))
    (fun s h => by simp at h; exact absurd (h.1.symm.trans h.2) (by decide)) v high tail]
  omega

/-- The combined total adds consolidation credits to proposer credits. -/
theorem propC_split {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) :
    Internal.propC tail high v = Internal.propN tail high v +
      (Internal.creditScan (fun s => decide (s = .consolidations))
        (fun s => decide (s = .consolidations)) v high tail) :=
  Internal.creditScan_or _ _ (fun s => decide (s = .rewards)) (fun s => decide (s =
    .consolidations))
    (fun _ => false) (fun s => decide (s = .consolidations))
    (fun s => by cases s <;> decide) (fun s => by cases s <;> decide)
    (fun s h => by simp at h; exact absurd (h.1.symm.trans h.2) (by decide))
    (fun s h => by simp at h) v high tail

/-- The proposer credits of two runs, one after the other, add. -/
theorem propN_append {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (post : Run config checks m y) (high v : ℕ) :
    Internal.propN (pre.append post) high v = Internal.propN pre high v + Internal.propN post high v
      :=
  Internal.creditScan_append _ _ v high pre post

/-- The gain of `C` credited gwei over `depth` epochs, at the reward rate `P`.

The credits count in whole increments rounded up, and each epoch's gain is rounded down. -/
def gainOn (preset : Preset) (depth P C : ℕ) : ℕ :=
  depth * ((((C + preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * P *
    (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) / WEIGHT_DENOMINATOR.toNat)

/-- The rounding slack of a key whose balance on R's branch took a sync debit that `high` omits.

It is one increment and the downward band less one.

R's branch budget includes a rounding step for each such key. -/
def bandR (events : List (BalanceEvent preset)) (v : ℕ) : ℕ :=
  if 0 < ((events.filter (·.source = .sync)).map (Internal.keyDebit v)).sum then
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1 else 0

/-- The sync credits to the key over the replayed events of one run. -/
def syncCr (events : List (BalanceEvent preset)) (v : ℕ) : ℕ :=
  (events.map (Internal.syncCredit v)).sum

/-- The sync debits of the key over the replayed events of one run. -/
def syncD (events : List (BalanceEvent preset)) (v : ℕ) : ℕ :=
  (events.map (Internal.syncDebit v)).sum

/-- A whistleblower's share of an amount at eleven tenths of three, rounded up.

It is `⌈33·x/(10·WRQ)⌉`, with the whistleblower quotient of the fork. -/
def wShare (preset : Preset) (fork : Fork) (x : ℕ) : ℕ :=
  (33 * x + 10 * (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) /
    (10 * (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)

/-- The band of each due consolidation entry of the state `X` that targets the key. -/
def bandX (X : BeaconState preset fork) (high v : ℕ) : ℕ :=
  preset.upwardBand * Internal.dueAt X high {UInt64.ofNat v}

/-- The initial slashing penalty of a key slashed on R's branch after the split, at the cap. -/
def slashW (t : PinTerms preset) (i : ℕ) : ℕ :=
  if t.slashedRB i = true then t.slashPenalty else 0

/-- The extra leak caused by sync debits on R's run from the finalized block.

It subtracts leak at the reserve's ceiling from leak at the run's highest effective balance.

The extra leak is zero if the key is withdrawable by R's next epoch.

Such a key is swept by R, so the leak is not charged. -/
def inducedR (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (i : ℕ) : ℕ :=
  if t.withdrawnRB i = true then 0
  else
    t.depthFin * (t.leakAt ((tail.balancePath.map fun z => effectiveAt z i).foldl max 0) i -
      t.leakAt (t.ebUp i) i)

/-- A key that R holds withdrawable by the next epoch has no induced leak. -/
theorem inducedR_of_withdrawn (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (i : ℕ) (withdrawn : t.withdrawnRB i = true) :
    Internal.inducedR t tail i = 0 := by
  simp [Internal.inducedR, withdrawn]

/-- A key that R does not hold withdrawable is charged the leak at its largest balance. -/
theorem inducedR_of_not_withdrawn (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (i : ℕ) (kept : t.withdrawnRB i = false) :
    Internal.inducedR t tail i =
      t.depthFin * (t.leakAt ((tail.balancePath.map fun z => effectiveAt z i).foldl max 0) i -
        t.leakAt (t.ebUp i) i) := by
  simp [Internal.inducedR, kept]

/-- The flows that can raise a key's balance on C above R's base, besides its epoch rewards. -/
def flowCredit (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tailC : Run config checks x y) (high : ℕ)
    (eventsC events eventsF : List (BalanceEvent preset)) (i : ℕ)
    -- The credits `cred` count the key's deposits by default.
    --
    -- For a previous-only key, the caller excludes deposits.
    (cred : ℕ := Internal.credC tailC high i) : ℕ :=
  -- The flows are its credits on C's branch.
  --
  -- They include its sync debits on R's branch and on the shared segment.
  cred + Internal.whistC tailC high i + Internal.syncCr eventsC i + Internal.syncD events i +
    Internal.syncD eventsF i +
    -- They also include the initial penalty of a slashing on R's branch.
    Internal.slashW t i

/-- The gain of a key's flows over the window, at eleven tenths in whole increments.

It is one floor of all the flows; the closure splits it by kind in aggregate.

Its rate is floored once, after the increments, as the gain of the credits is.

A gain-carrying run starts at the split, so the gain runs over at most the shorter window. -/
def flowGain (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tailC : Run config checks x y) (high : ℕ)
    (eventsC events eventsF : List (BalanceEvent preset)) (i : ℕ)
    (cred : ℕ := Internal.credC tailC high i) : ℕ :=
  min t.depth t.depthFin * (11 * Internal.flowCredit t tailC high eventsC events eventsF i cred /
    (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * t.perIncrement *
      (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat)

/-- The flow gain of a key whose rise is on its kept arm, or that R's registry does not hold.

On the other arm the rise is the key's whole headroom, which holds its gains already.

A key that R's registry does not hold is charged here only in the low regime.

At a high rate the reserve charges it up to the cap. -/
def flowK (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tailC : Run config checks x y) (high : ℕ)
    (eventsC events eventsF : List (BalanceEvent preset)) (i : ℕ)
    (cred : ℕ := Internal.credC tailC high i) : ℕ :=
  if t.keptArm i = true ∨ (i ∉ t.positions ∧ t.gainHigh = false) then
    Internal.flowGain t tailC high eventsC events eventsF i cred
  else 0

/-- One unit of gain for a key with any flow.

A flow can raise the key's effective balance by one more increment than its rewards alone. -/
def unitK (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tailC : Run config checks x y) (high : ℕ)
    (eventsC events eventsF : List (BalanceEvent preset)) (i : ℕ)
    (cred : ℕ := Internal.credC tailC high i) : ℕ :=
  if 0 < Internal.flowCredit t tailC high eventsC events eventsF i cred then t.unitGain else 0

/-- The terms of a key's rise that the third window adds.

They are its sync debits on the shared segment, its flow gain and its unit.

They also include the leak that its sync debits on R's branch induce. -/
def keyExtra (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {x' y' : ForkedBeaconState preset}
    (tailC : Run config checks x' y') (high : ℕ)
    (eventsC events eventsF : List (BalanceEvent preset)) (i : ℕ)
    (cred : ℕ := Internal.credC tailC high i) : ℕ :=
  Internal.syncD eventsF i + Internal.flowK t tailC high eventsC events eventsF i cred +
    Internal.unitK t tailC high eventsC events eventsF i cred + Internal.inducedR t tail i

/-- The sync debits of a key over a list of events are the debits of its sync events. -/
theorem sum_syncDebit_eq (events : List (BalanceEvent preset)) (v : ℕ) :
    (events.map (Internal.syncDebit v)).sum =
      ((events.filter (·.source = .sync)).map (Internal.keyDebit v)).sum :=
  Base.sum_map_ite_eq_sum_filter (fun e : BalanceEvent preset => e.source = .sync)
    (Internal.keyDebit v) events

/-- The rounding band of a key is the band if the key has a sync debit, and zero otherwise. -/
theorem bandR_eq (events : List (BalanceEvent preset)) (v : ℕ) :
    Internal.bandR events v = if 0 < (events.map (Internal.syncDebit v)).sum then
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1 else 0 := by
  unfold Internal.bandR
  rw [← Internal.sum_syncDebit_eq]

/-- A key's credit in an event is at most the event's credit limit. -/
private theorem keyCredit_le_creditLimit (i : ℕ) (e : BalanceEvent preset)
    (bounded : e.credits ≤ e.creditLimit) : Internal.keyCredit i e ≤ e.creditLimit := by
  refine le_trans ?_ bounded
  unfold Internal.keyCredit
  by_cases within : i < e.after.state.balances.data.size
  · exact Finset.single_le_sum (f := fun j =>
      actualBalanceAt e.after j - actualBalanceAt e.before j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr within)
  · have missing : actualBalanceAt e.after i = 0 := by
      simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt within)]
    omega

/-- The stages of an epoch replay record no slashing event with a credit limit. -/
private theorem epochReplayAction_slashing_credit {fork : Fork} (k : EpochStage)
    {pre post : BalanceReplay preset fork}
    (held : ∀ e ∈ pre.2, e.source = .slashings → e.creditLimit = 0)
    (ok : epochReplayAction (config := config) (checks := checks) k pre = .ok post) :
    ∀ e ∈ post.2, e.source = .slashings → e.creditLimit = 0 := by
  have carried : ∀ {a : BeaconState preset fork → Except TransitionError (BeaconState preset fork)},
      carryBalance a pre = .ok post → ∀ e ∈ post.2, e.source = .slashings → e.creditLimit = 0 := by
    intro a ok'
    simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok'
    obtain ⟨_, _, rfl⟩ := ok'
    exact held
  have unchanged : (pure pre : Except TransitionError (BalanceReplay preset fork)) = .ok post →
      ∀ e ∈ post.2, e.source = .slashings → e.creditLimit = 0 := by
    intro ok'
    simp only [pure, Except.pure, Except.ok.injEq] at ok'
    subst ok'
    exact held
  cases k
  case justification =>
    simp only [epochReplayAction] at ok
    exact carried ok
  case inactivity =>
    simp only [epochReplayAction] at ok
    split at ok
    · exact carried ok
    · exact unchanged ok
  case rewards =>
    simp only [epochReplayAction] at ok
    refine replayRewards_induction (config := config)
      (fun p => ∀ e ∈ p.2, e.source = .slashings → e.creditLimit = 0) ?_ ?_ held ok
    · intro pre' post' index reward held' ok'
      obtain ⟨_, _, _, _, events⟩ := recordBalance_single ok'
      rw [events]
      intro e member source
      rcases List.mem_append.mp member with old | new
      · exact held' e old source
      · obtain rfl := List.mem_singleton.mp new
        exact absurd source (by simp)
    · intro src pre' post' index penalty pen held' ok'
      obtain ⟨_, _, _, _, events⟩ := recordBalance_single ok'
      rw [events]
      intro e member source
      rcases List.mem_append.mp member with old | new
      · exact held' e old source
      · obtain rfl := List.mem_singleton.mp new
        have same : src = .slashings := source
        rcases pen with h | h <;> rw [h] at same <;> cases same
  case registry =>
    simp only [epochReplayAction] at ok
    exact carried ok
  case slashings =>
    simp only [epochReplayAction, recordBalance, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨⟨credit, debit⟩, limited, after, -, rfl⟩ := ok
    simp only [Prod.mk.injEq] at limited
    obtain ⟨_, _, zero, _⟩ := limited
    intro e member source
    rcases List.mem_append.mp member with old | new
    · exact held e old source
    · obtain rfl := List.mem_singleton.mp new
      exact zero.symm
  case eth1Reset =>
    simp only [epochReplayAction] at ok
    split at ok
    · exact carried ok
    · exact unchanged ok
  case pendingDeposits | pendingConsolidations =>
    simp only [epochReplayAction] at ok
    split at ok
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, rfl⟩ := ok
      intro e member source
      rcases List.mem_append.mp member with old | new
      · exact held e old source
      · obtain rfl := List.mem_singleton.mp new
        exact absurd source (by simp)
    · exact unchanged ok
  all_goals
    simp only [epochReplayAction] at ok
    exact unchanged ok

/-- A slot step records no slashing event with a credit limit. -/
private theorem slot_slashing_credit {m n : ForkedBeaconState preset}
    {ok : advanceSlotAcross config checks m = .ok n}
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    ∀ e ∈ events, e.source = .slashings → e.creditLimit = 0 := by
  intro e member source
  obtain ⟨advanced, cached, crossings, -, -, -, crossingOk, split⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  have notCrossing : e ∉ crossings := fun inside => by
    have crossing := upgradeBalanceReplay_crossing crossingOk e inside
    rw [crossing] at source
    cases source
  rcases split with ⟨-, rfl⟩ |
    ⟨middle, -, updated, recorded, recordOk, -, -, -, -, -, -, -, shape, -⟩
  · exact absurd member notCrossing
  · rw [shape] at member
    rcases List.mem_append.mp member with inside | inside
    · exact EpochTrace.induction_on
        (fun _ p => ∀ e ∈ p.2, e.source = .slashings → e.creditLimit = 0)
        (epochBalanceReplay_trace recordOk) (fun e member => by simp at member)
        (fun k _ a b ok held => epochReplayAction_slashing_credit k held ok) e inside source
    · exact absurd inside notCrossing

/-- A block event credits a key only by proposer, whistleblower or sync rewards, or a deposit. -/
private theorem block_event_credit {g : ForkedBeaconState preset} {fork : Fork}
    -- The states before and after a block, its execution engine and the signed block.
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at the state before the block.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The state before the block is reached by a run from `g`.
    (shared : Run config checks g ⟨fork, s⟩)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A registry position and a list of events.
    (i : ℕ)
    {events : List (BalanceEvent preset)}
    -- The replay of the block step records those events.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events)
    -- Each event credits at most its credit limit.
    (bounded : ∀ e ∈ events, e.credits ≤ e.creditLimit) :
    -- Each event credits the key at most the sum of the terms below.
    ∀ e ∈ events, Internal.keyCredit i e ≤
      -- The first term is its credit in a rewards or consolidations event.
      (if e.source = .rewards ∨ e.source = .consolidations then Internal.keyCredit i e else 0) +
        -- The second term is its credit in a slashings event, and the third its sync credit.
        (if e.source = .slashings then Internal.keyCredit i e else 0) + Internal.syncCredit i e +
        -- The fourth is its credit in a deposits event.
        (if e.source = .deposits then Internal.keyCredit i e else 0) := by
  intro e member
  obtain ⟨-, positive⟩ := Step.balanceEvents_credit_sources_any_fork
    (Step.block engine signed due ok) (.refl _) (run_justified_separated shared genesis).1
    replayed e member
  have limit := keyCredit_le_creditLimit i e (bounded e member)
  by_cases rc : e.source = .rewards ∨ e.source = .consolidations
  · simp only [rc, ↓reduceIte]
    omega
  by_cases sl : e.source = .slashings
  · simp [sl]
  by_cases sy : e.source = .sync
  · simp [sy, Internal.syncCredit, Internal.keyCredit]
  -- A deposits event of a block credits a key only before Electra.
  by_cases dp : e.source = .deposits
  · rw [ite_eq_left_of_eq_true _ _ (eq_true dp)]
    omega
  have zero : e.creditLimit = 0 := by
    by_contra pos
    rcases positive (Nat.pos_of_ne_zero pos) with h | h | h | h | h
    · exact rc (.inl h)
    · exact sy h
    · exact sl h
    · exact dp h
    · exact rc (.inr h)
  simp only [rc, sl, dp, ↓reduceIte]
  omega

/-- Outside epoch rewards, a slot event credits only deposits, consolidations or sync rewards.

The step does not cross into PQ. -/
private theorem slot_event_credit {g m n : ForkedBeaconState preset}
    -- One slot, with the upgrades due at the slot it reaches, leads from `m` to `n`.
    {ok : advanceSlotAcross config checks m = .ok n}
    -- The state `m` is reached by a run from `g`.
    (shared : Run config checks g m)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    (within : PqUncrossed m.fork n.fork)
    -- A registry position and a list of events.
    (i : ℕ) {events : List (BalanceEvent preset)}
    -- The replay of the slot step records those events.
    (replayed : (Step.slot ok).balanceEvents = .ok events)
    -- Each event credits at most its credit limit.
    (bounded : ∀ e ∈ events, e.credits ≤ e.creditLimit) :
    -- Each event other than rewards credits the key at most the sum of the terms below.
    ∀ e ∈ events, e.source ≠ .rewards → Internal.keyCredit i e ≤
      -- The first term is its credit in a consolidations or deposits event.
      (if e.source = .consolidations ∨ e.source = .deposits then Internal.keyCredit i e else 0) +
        -- The second term is its sync credit.
        Internal.syncCredit i e := by
  intro e member notRewards
  obtain ⟨-, positive⟩ := Step.balanceEvents_credit_sources_any_fork (Step.slot ok)
    within (run_justified_separated shared genesis).1 replayed e member
  have limit := keyCredit_le_creditLimit i e (bounded e member)
  by_cases cd : e.source = .consolidations ∨ e.source = .deposits
  · simp [cd]
  by_cases sy : e.source = .sync
  · simp [sy, Internal.syncCredit, Internal.keyCredit]
  have zero : e.creditLimit = 0 := by
    by_contra pos
    rcases positive (Nat.pos_of_ne_zero pos) with h | h | h | h | h
    · exact notRewards h
    · exact sy h
    · exact pos (slot_slashing_credit replayed e member h)
    · exact cd (.inr h)
    · exact cd (.inl h)
  simp only [cd, ↓reduceIte]
  omega

/-- A bound for each selected event gives the bound for the sums of the credits that it splits. -/
private theorem sum_credits_split (events : List (BalanceEvent preset))
    (f g : BalanceEvent preset → ℕ) (r p q : BalanceSource → Bool)
    (each : ∀ e ∈ events, r e.source = true →
      f e ≤ (if p e.source = true then f e else 0) + (if q e.source = true then f e else 0) +
        g e) :
    ((events.filter (r ·.source)).map f).sum ≤ ((events.filter (p ·.source)).map f).sum +
      ((events.filter (q ·.source)).map f).sum + (events.map g).sum := by
  have ite (p : BalanceSource → Bool) : ((events.filter (p ·.source)).map f).sum =
      (events.map fun e => if p e.source = true then f e else 0).sum := by
    simpa only [Bool.decide_eq_true] using
      (Base.sum_map_ite_eq_sum_filter (fun e => p e.source = true) f events).symm
  rw [ite, ite, ite, ← List.sum_map_add, ← List.sum_map_add]
  refine List.sum_le_sum fun e member => ?_
  by_cases hr : r e.source = true
  · simp only [hr, ↓reduceIte]
    exact each e member hr
  · simp only [hr]
    exact Nat.zero_le _

/-- Proposer, whistleblower and sync rewards, and block deposits, bound a key's block credits. -/
private theorem block_credit_split {g : ForkedBeaconState preset} {fork : Fork}
    -- The states before and after a block, its execution engine and the signed block.
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at the state before the block.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The state before the block is reached by a run from `g`.
    (shared : Run config checks g ⟨fork, s⟩)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A registry position and a list of events.
    (i : ℕ)
    {events : List (BalanceEvent preset)}
    -- The replay of the block step records those events.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events)
    -- Each event credits at most its credit limit.
    (bounded : ∀ e ∈ events, e.credits ≤ e.creditLimit) :
    -- The credits of the events to the key are at most the sum of four sums.
    (events.map (Internal.keyCredit i)).sum ≤
      -- The first sum is its credits in rewards and consolidations events.
      ((events.filter fun x => decide (x.source = .rewards ∨ x.source = .consolidations)).map
        (Internal.keyCredit i)).sum +
      -- The second sum is its credits in slashings events.
      ((events.filter fun x => decide (x.source = .slashings)).map (Internal.keyCredit i)).sum +
      -- The third sum is its sync credits.
      (events.map (Internal.syncCredit i)).sum +
      -- The fourth sum is its credits in deposits events.
      ((events.filter fun x => decide (x.source = .deposits)).map (Internal.keyCredit i)).sum := by
  have each := block_event_credit shared genesis i replayed bounded
  -- The deposits ride with the sync credits in the third sum.
  have split := sum_credits_split events (Internal.keyCredit i)
    (fun e => Internal.syncCredit i e + if e.source = .deposits then Internal.keyCredit i e else 0)
    (fun _ => true) (fun s => decide (s = .rewards ∨ s = .consolidations))
    (fun s => decide (s = .slashings)) (fun e m _ => by
      have := each e m
      simp only [decide_eq_true_eq]
      omega)
  have deposits : ((events.filter fun x => decide (x.source = .deposits)).map
      (Internal.keyCredit i)).sum =
      (events.map fun e => if e.source = .deposits then Internal.keyCredit i e else 0).sum := by
    simpa only [Bool.decide_eq_true] using (Base.sum_map_ite_eq_sum_filter
      (fun e => e.source = .deposits) (Internal.keyCredit i) events).symm
  rw [List.sum_map_add] at split
  simp only [List.filter_true] at split
  omega

/-- The slot credits of a step to a key, other than rewards, fit consolidations, deposits, sync.

The step does not cross into PQ. -/
private theorem slot_credit_split {g m n : ForkedBeaconState preset}
    -- One slot, with the upgrades due at the slot it reaches, leads from `m` to `n`.
    {ok : advanceSlotAcross config checks m = .ok n}
    -- The state `m` is reached by a run from `g`.
    (shared : Run config checks g m)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    (within : PqUncrossed m.fork n.fork)
    -- A registry position and a list of events.
    (i : ℕ) {events : List (BalanceEvent preset)}
    -- The replay of the slot step records those events.
    (replayed : (Step.slot ok).balanceEvents = .ok events)
    -- Each event credits at most its credit limit.
    (bounded : ∀ e ∈ events, e.credits ≤ e.creditLimit) :
    -- The credits to the key in events other than rewards are at most the sum of two sums.
    ((events.filter fun x => decide (x.source ≠ .rewards)).map (Internal.keyCredit i)).sum ≤
      -- The first sum is its credits in consolidations and deposits events.
      ((events.filter fun x => decide (x.source = .consolidations ∨ x.source = .deposits)).map
        -- The second sum is its sync credits.
        (Internal.keyCredit i)).sum + (events.map (Internal.syncCredit i)).sum := by
  have each := slot_event_credit shared genesis within i replayed bounded
  -- No source passes the third test, so its sum is zero.
  simpa using sum_credits_split events (Internal.keyCredit i) (Internal.syncCredit i)
    (fun s => decide (s ≠ .rewards)) (fun s => decide (s = .consolidations ∨ s = .deposits))
    (fun _ => false) (fun e m notRewards => by simpa using each e m (by simpa using notRewards))

/-- The events of a step are within their credit limits. -/
private theorem step_events_bounded {g m n : ForkedBeaconState preset}
    (shared : Run config checks g m) (genesis : Genesis config checks g)
    (step : Step config checks m n)
    {events : List (BalanceEvent preset)} (ok : step.balanceEvents = .ok events) :
    ∀ e ∈ events, e.credits ≤ e.creditLimit := by
  have run := DirectSafety.Apriori.Internal.single_balanceEvents step ok
  obtain ⟨found, foundOk, bounded⟩ := Run.balanceEvents_bounded_any_fork shared
    (Run.nil.snoc step) genesis (getCurrentEpoch n.state).toNat
  rw [run] at foundOk
  cases foundOk
  exact fun e member => (bounded e member).1

/-- Proposer, whistleblower and sync rewards and block deposits bound a key's block credits. -/
private theorem block_credit_le_sources {g m n : ForkedBeaconState preset}
    -- The state `m` is reached by a run from `g`.
    (shared : Run config checks g m)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A step from `m` to `n`.
    (step : Step config checks m n)
    -- The step is not a slot step.
    (notSlot : ∀ ok, step ≠ Step.slot ok)
    -- A registry position and a list of events.
    (i : ℕ)
    {events : List (BalanceEvent preset)}
    -- The replay of the step records those events.
    (replayed : step.balanceEvents = .ok events) :
    -- All credits of the step to the key are at most the sum of four terms.
    Internal.stepCredit (fun _ => true) (fun _ => true) i step ≤
      -- The first term is its credits from rewards and consolidations.
      Internal.stepCredit (fun s => decide (s = .rewards ∨ s = .consolidations))
        (fun s => decide (s = .consolidations ∨ s = .deposits)) i step +
      -- The second term is its credits from slashings.
      Internal.stepCredit (fun s => decide (s = .slashings)) (fun _ => false) i step +
      -- The third term is its sync credits in the events.
      (events.map (Internal.syncCredit i)).sum +
      -- The fourth term is its credits from block deposits.
      Internal.stepCredit (fun s => decide (s = .deposits)) (fun _ => false) i step := by
  have bounded := step_events_bounded shared genesis step replayed
  cases step with
  | block engine signed due ok =>
    have split := block_credit_split shared genesis i replayed bounded
    simp only [Internal.stepCredit, replayed, Except.toOption, Option.getD_some, List.filter_true]
      at split ⊢
    omega
  | slot ok => exact absurd rfl (notSlot ok)

/-- The credits of a block step to a key are at most its gross credits and its block deposits. -/
theorem block_credit_le_gross {g : ForkedBeaconState preset} {f : Fork}
    -- The states before and after a block, its execution engine and the signed block.
    {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f}
    -- No fork upgrade is due at the state before the block.
    {due : upgradeDue config ⟨f, s⟩ = false}
    -- The block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The state before the block is reached by a run from `g`.
    (shared : Run config checks g ⟨f, s⟩)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A registry position.
    (i : ℕ) :
    -- All credits of the block step to the key are at most the sum of two terms.
    Internal.stepCredit (fun _ => true) (fun _ => true) i (Step.block engine signed due ok) ≤
      -- The first term is its credits from rewards, slashings and sync.
      Internal.stepCredit (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ =>
        false) i
        (Step.block engine signed due ok) +
      -- The second is its block deposits: no consolidation or other source of a block credits.
      Internal.stepCredit (fun s => decide (s = .deposits)) (fun _ => false) i
        (Step.block engine signed due ok) := by
  obtain ⟨events, replayed⟩ := (Step.block engine signed due ok :
    Step config checks ⟨f, s⟩ ⟨f, t⟩).balanceEvents_ok_any_fork
  have bounded := step_events_bounded shared genesis (Step.block engine signed due ok)
    replayed
  have noCons := Step.block_balanceEvents_no_consolidations replayed
  have split : (events.map (Internal.keyCredit i)).sum ≤ ((events.filter fun e => decide
      (e.source = .rewards ∨ e.source = .slashings ∨ e.source = .sync)).map (Internal.keyCredit
        i)).sum + ((events.filter fun e => decide (e.source = .deposits)).map
          (Internal.keyCredit i)).sum := by
    simpa using sum_credits_split events (Internal.keyCredit i) (fun _ => 0) (fun _ => true)
      (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync))
      (fun s => decide (s = .deposits))
      fun e member _ => by
        have each := block_event_credit shared genesis i replayed bounded e member
        by_cases kept : e.source = .rewards ∨ e.source = .slashings ∨ e.source = .sync
        · simp [kept]
        · simp only [not_or] at kept
          simp [kept.1, kept.2.1, kept.2.2, noCons e member, Internal.syncCredit] at each ⊢
          omega
  simp only [Internal.stepCredit, replayed, Except.toOption, Option.getD_some]
  simpa using split

/-- A block step raises a key's balance by at most its gross credits and its block deposits. -/
theorem block_balance_le_gross {g : ForkedBeaconState preset} {f : Fork}
    -- The states before and after a block, its execution engine and the signed block.
    {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f}
    -- No fork upgrade is due at the state before the block.
    {due : upgradeDue config ⟨f, s⟩ = false}
    -- The block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The state before the block is reached by a run from `g`.
    (shared : Run config checks g ⟨f, s⟩)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A registry position.
    (i : ℕ) :
    -- The key's balance after the block is at most the sum of three terms.
    actualBalanceAt (⟨f, t⟩ : ForkedBeaconState preset) i ≤
      -- The first two are its balance before and its credits from rewards, slashings and sync.
      actualBalanceAt (⟨f, s⟩ : ForkedBeaconState preset) i + Internal.stepCredit
        (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ => false) i
        (Step.block engine signed due ok) +
      -- The third term is its credits from block deposits.
      Internal.stepCredit (fun s => decide (s = .deposits)) (fun _ => false) i
        (Step.block engine signed due ok) := by
  obtain ⟨events, replayed⟩ := (Step.block engine signed due ok :
    Step config checks ⟨f, s⟩ ⟨f, t⟩).balanceEvents_ok_any_fork
  have base := Internal.step_balance_le_events (Step.block engine signed due ok :
    Step config checks ⟨f, s⟩ ⟨f, t⟩) i replayed
  have credit := Internal.block_credit_le_gross (due := due) (ok := ok) shared genesis i
  simp only [Internal.stepCredit, replayed, Except.toOption, Option.getD_some,
    List.filter_true] at credit ⊢
  omega

/-- The replay bounds credits by source, using net credits for a block step. -/
theorem step_credit_le_sources {g m n : ForkedBeaconState preset}
    -- The state `m` is reached by a run from `g`.
    (shared : Run config checks g m)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A step from `m` to `n`.
    (step : Step config checks m n) (within : PqUncrossed m.fork n.fork)
    -- A registry position and a list of events.
    (i : ℕ) {events : List (BalanceEvent preset)}
    -- The replay of the step records those events.
    (replayed : step.balanceEvents = .ok events) :
    -- Its net rise at a block and its slot credits other than rewards are at most four terms.
    Internal.stepNet i step + Internal.stepCredit (fun _ => false) (fun s => decide (s ≠ .rewards))
      i step ≤
      -- The first is its block rewards and consolidations, or slot consolidations and deposits.
      Internal.stepCredit (fun s => decide (s = .rewards ∨ s = .consolidations))
        (fun s => decide (s = .consolidations ∨ s = .deposits)) i step +
      -- The second term is its credits from slashings at a block.
      Internal.stepCredit (fun s => decide (s = .slashings)) (fun _ => false) i step +
      -- The third term is its sync credits in the events.
      (events.map (Internal.syncCredit i)).sum +
      -- The fourth term is its credits from block deposits, which count apart.
      Internal.stepCredit (fun s => decide (s = .deposits)) (fun _ => false) i step := by
  have bounded := step_events_bounded shared genesis step replayed
  have base := Internal.step_balance_le_events step i replayed
  cases step with
  | block engine signed due ok =>
    have split := block_credit_le_sources shared genesis (Step.block engine signed due ok)
      (by intro ok' h; cases h) i replayed
    simp only [Internal.stepNet, Internal.stepCredit, replayed, Except.toOption, Option.getD_some,
      List.filter_false, List.map_nil, List.sum_nil, List.filter_true] at base split ⊢
    omega
  | slot ok =>
    have split := slot_credit_split shared genesis within i replayed bounded
    simp only [Internal.stepNet, Internal.stepCredit, replayed, Except.toOption, Option.getD_some,
      List.filter_false, List.map_nil, List.sum_nil] at split ⊢
    omega

/-- A step's gross credits, with its slot credits other than rewards, are within the sources. -/
private theorem step_gross_le_sources {g m n : ForkedBeaconState preset}
    -- The state `m` is reached by a run from `g`.
    (shared : Run config checks g m)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A step from `m` to `n`.
    (step : Step config checks m n) (within : PqUncrossed m.fork n.fork)
    -- A registry position and a list of events.
    (i : ℕ) {events : List (BalanceEvent preset)}
    -- The replay of the step records those events.
    (replayed : step.balanceEvents = .ok events) :
    -- Its gross credits at a block and its slot credits other than rewards are at most three terms.
    Internal.stepCredit (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ =>
      false) i
        step + Internal.stepCredit (fun _ => false) (fun s => decide (s ≠ .rewards)) i step ≤
      -- The first is its block rewards and consolidations, or slot consolidations and deposits.
      Internal.stepCredit (fun s => decide (s = .rewards ∨ s = .consolidations))
        (fun s => decide (s = .consolidations ∨ s = .deposits)) i step +
      -- The second term is its credits from slashings at a block.
      Internal.stepCredit (fun s => decide (s = .slashings)) (fun _ => false) i step +
      -- The third term is its sync credits in the events.
      (events.map (Internal.syncCredit i)).sum ∧
    -- Its net rise at a block is at most its gross credits and its block deposits.
    Internal.stepNet i step ≤ Internal.stepCredit
      (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ => false) i step +
      Internal.stepCredit (fun s => decide (s = .deposits)) (fun _ => false) i step ∧
    -- Its slot credits other than rewards are at most those of consolidations and deposits.
    Internal.stepCredit (fun _ => false) (fun s => decide (s ≠ .rewards)) i step ≤
      Internal.stepCredit (fun _ => false)
        (fun s => decide (s = .consolidations ∨ s = .deposits)) i step := by
  have bounded := step_events_bounded shared genesis step replayed
  cases step with
  | block engine signed due ok =>
    -- each gross credit is a proposer, a whistleblower or a sync credit
    have split := sum_credits_split events (Internal.keyCredit i) (Internal.syncCredit i)
      (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync))
      (fun s => decide (s = .rewards ∨ s = .consolidations)) (fun s => decide (s = .slashings))
      fun e _ kept => by
        simp only [decide_eq_true_eq] at kept ⊢
        rcases kept with h | h | h <;> simp [h, Internal.syncCredit, Internal.keyCredit]
    have gross := Internal.block_balance_le_gross (engine := engine) (signed := signed) (due := due)
      (ok := ok) shared genesis i
    simp only [Internal.stepNet, Internal.stepCredit, replayed, Except.toOption, Option.getD_some,
      List.filter_false, List.map_nil, List.sum_nil] at gross split ⊢
    omega
  | slot ok =>
    have split := slot_credit_split shared genesis within i replayed bounded
    have zero := (Internal.slot_syncDebit_zero ok replayed i).2
    simp only [Internal.stepNet, Internal.stepCredit, replayed, Except.toOption, Option.getD_some,
      List.filter_false, List.map_nil, List.sum_nil] at split ⊢
    omega

/-- The replay bounds credits by source, using gross credits for block steps. -/
private theorem credits_le_scans {g x y : ForkedBeaconState preset}
    -- The state `x` is reached by a run from `g`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run from `x` to `y`.
    (tail : Run config checks x y) (within : PqUncrossed x.fork y.fork)
    -- A registry position, an epoch `high` and a list of events.
    (i high : ℕ) {events : List (BalanceEvent preset)}
    -- The replay of the run's steps that start by epoch `high + 1` records those events.
    (replayed : tail.balanceEvents high = .ok events) :
    -- Its gross block credits and slot credits other than epoch rewards are at most three terms.
    Internal.grossScan i high tail + (Internal.creditScan (fun _ => false) (fun s => decide (s ≠
      .rewards)) i high tail) ≤
      -- The first is its block rewards and consolidations, and slot consolidations and deposits.
      Internal.creditScan (fun s => decide (s = .rewards ∨ s = .consolidations))
        (fun s => decide (s = .consolidations ∨ s = .deposits)) i high tail +
      -- The others are its whistleblower credits and its sync credits; block deposits stay out.
      Internal.whistC tail high i + (events.map (Internal.syncCredit i)).sum ∧
    -- Its net rise at blocks is at most its gross block credits and its uncut block deposits.
    Internal.netScan i high tail ≤ Internal.grossScan i high tail + Internal.topUpScan tail high i ∧
    -- Its slot credits other than epoch rewards are at most those of consolidations and deposits.
    (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i high tail) ≤
      (Internal.creditScan (fun _ => false)
        (fun s => decide (s = .consolidations ∨ s = .deposits)) i high tail) := by
  induction tail generalizing events with
  | nil =>
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at replayed
    subst replayed
    simp [Internal.topUpScan, Internal.whistC, Internal.grossScan, Internal.netScan_nil,
      Internal.creditScan_nil]
  | @snoc middle last pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    obtain ⟨previous, previousNet, previousSlot⟩ :=
      ih (within.prefix step.chainStep.fork_le) priorOk
    simp only [Internal.whistC, Internal.grossScan, Internal.topUpScan] at previous previousNet ⊢
    by_cases selected : (getCurrentEpoch middle.state).toNat ≤ high + 1
    · simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      obtain ⟨one, oneNet, oneSlot⟩ := step_gross_le_sources (shared.append pre) genesis step
        (pre.pqUncrossed_suffix within) i addedOk
      simp only [Internal.netScan_snoc, Internal.creditScan_snoc, selected, ↓reduceIte,
        List.map_append, List.sum_append]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [selected, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
      obtain rfl := rest
      simp only [Internal.netScan_snoc, Internal.creditScan_snoc, selected, ↓reduceIte]
      exact ⟨previous, previousNet, previousSlot⟩

/-- The replay bounds credits by source, using gross credits for block steps. -/
theorem credits_le_sources {g x y : ForkedBeaconState preset}
    -- The state `x` is reached by a run from `g`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run from `x` to `y`.
    (tail : Run config checks x y) (within : PqUncrossed x.fork y.fork)
    -- A registry position, an epoch `high` and a list of events.
    (i high : ℕ) {events : List (BalanceEvent preset)}
    -- The replay of the run's steps that start by epoch `high + 1` records those events.
    (replayed : tail.balanceEvents high = .ok events) :
    -- Add its gross block credits, slot credits other than epoch rewards and cut block deposits.
    Internal.grossScan i high tail + (Internal.creditScan (fun _ => false) (fun s => decide (s ≠
      .rewards)) i high tail) + Internal.topUpC tail high i ≤
      Internal.credC tail high i + Internal.whistC tail high i + (events.map
        -- Add its sync credits.
        (Internal.syncCredit i)).sum ∧
    -- So its net rise at blocks is at most its gross block credits and its uncut block deposits.
    Internal.netScan i high tail ≤ Internal.grossScan i high tail + Internal.topUpScan tail high i ∧
    -- Its slot credits other than epoch rewards are at most those of consolidations and deposits.
    (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i high tail) ≤
      (Internal.creditScan (fun _ => false)
        (fun s => decide (s = .consolidations ∨ s = .deposits)) i high tail) := by
  obtain ⟨scans, net, slot⟩ := credits_le_scans shared genesis tail within i high replayed
  refine ⟨?_, net, slot⟩
  unfold Internal.credC
  omega

/-- The credits of a switch step, whole, and of the runs around it are at most the sources. -/
theorem flip_credits_le_sources {g x s s' y : ForkedBeaconState preset}
    -- The state `x` is reached by a run from `g`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run to `s`, a step from `s` to `s'` and a run from `s'` to `y`.
    (pre : Run config checks x s) (step : Step config checks s s') (post : Run config checks s' y)
    (within : PqUncrossed x.fork y.fork)
    -- The step is not a slot step.
    (notSlot : ∀ ok, step ≠ Step.slot ok)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- A registry position and an epoch `high`.
    (i high : ℕ)
    -- The step starts by epoch `high + 1`.
    (inside : (getCurrentEpoch s.state).toNat ≤ high + 1)
    -- A list of events.
    {events : List (BalanceEvent preset)}
    -- The replay of the whole run's steps that start by epoch `high + 1` records those events.
    (replayed : ((pre.snoc step).append post).balanceEvents high = .ok events) :
    -- Before the step, read its net block rise and its slot credits other than epoch rewards.
    (Internal.netScan i high pre + (Internal.creditScan (fun _ => false) (fun s => decide (s ≠
      .rewards)) i high
        -- Add all the credits of the step to the key.
        pre) + Internal.stepCredit (fun _ => true) (fun _ => true) i step +
      -- Add its net block rise and its slot credits other than epoch rewards after the step.
      (Internal.netScan i high post + (Internal.creditScan (fun _ => false) (fun s => decide (s ≠
        .rewards)) i high
        -- That sum is at most its rewards, consolidations and deposits over the whole run.
        post)) ≤ Internal.credC ((pre.snoc step).append post) high i +
      -- Add its whistleblower and sync credits over the whole run.
      Internal.whistC ((pre.snoc step).append post) high i + (events.map (Internal.syncCredit
        i)).sum) ∧
    -- The same bound holds with its gross block credits before the step.
    (Internal.grossScan i high pre + (Internal.creditScan (fun _ => false) (fun s => decide (s ≠
      .rewards)) i high
        pre) + Internal.stepCredit (fun _ => true) (fun _ => true) i step +
      (Internal.netScan i high post + (Internal.creditScan (fun _ => false) (fun s => decide (s ≠
        .rewards)) i high
        post)) ≤ Internal.credC ((pre.snoc step).append post) high i +
      Internal.whistC ((pre.snoc step).append post) high i + (events.map (Internal.syncCredit
        i)).sum) := by
  obtain ⟨e1, replayed1⟩ := pre.balanceEvents_ok_any_fork high
  obtain ⟨es, replayedS⟩ := step.balanceEvents_ok_any_fork
  obtain ⟨e2, replayed2⟩ := post.balanceEvents_ok_any_fork high
  have snoc : (pre.snoc step).balanceEvents high = .ok (e1 ++ es) := by
    simp [Run.balanceEvents, replayed1, replayedS, inside]
    rfl
  have whole := DirectSafety.Apriori.Internal.balanceEvents_append (pre.snoc step) post high snoc
    replayed2
  rw [whole] at replayed
  obtain rfl := Except.ok.inj replayed
  have first := Internal.credits_le_sources shared genesis pre
    (((Run.nil.snoc step).append post).pqUncrossed_prefix within) i high replayed1
  have last := Internal.credits_le_sources (shared.append (pre.snoc step)) genesis post
    ((pre.snoc step).pqUncrossed_suffix within) i high replayed2
  have middle := block_credit_le_sources (shared.append pre) genesis step notSlot i
    replayedS
  -- from Electra a block deposit credits nothing
  have quiet := Internal.step_topUp_of_electra step
    (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)) i
  unfold Internal.credC Internal.whistC
  rw [Internal.topUpC_of_electra _ electra]
  rw [Internal.creditScan_append, Internal.creditScan_append, Internal.creditScan_snoc,
    Internal.creditScan_snoc]
  simp only [inside, ↓reduceIte]
  unfold Internal.credC Internal.whistC at first last
  rw [Internal.topUpC_of_electra pre electra,
    Internal.topUpScan_of_electra pre electra] at first
  rw [Internal.topUpC_of_electra post
      (Nat.le_trans electra (fork_le_of_chainSteps (pre.snoc step).chainSteps)),
    Internal.topUpScan_of_electra post
      (Nat.le_trans electra (fork_le_of_chainSteps (pre.snoc step).chainSteps))] at last
  simp only [List.map_append, List.sum_append] at first last ⊢
  exact ⟨by omega, by omega⟩

/-- The churn that the queue window pays for a departure charge at a fork.

From Electra it is the charge's amount, the effective balance at the exit call.

Before Electra the churn counts exits, and the window pays one cap for each. -/
def chargePrice (preset : Preset) (fork : Fork) (c : DepartureCharge) : ℕ :=
  if .pectra ≤ fork then c.amount else preset.MAX_EFFECTIVE_BALANCE.toNat

/-- The price of the key's departure charge on a run, or 0.

From Electra it is the charge's amount, the effective balance at the exit call.

Before Electra it is the cap.

The price is read at the fork of the run's start, so the pin drift reads it on runs in one fork.

A key has a charge only if its exit was not assigned at the run's start.

Only a charge whose exit epoch is at most the run's last epoch counts. -/
def exitQ {x y : ForkedBeaconState preset} (tail : Run config checks x y) (v : ℕ) : ℕ :=
  ((tail.departureCharges.find? fun c =>
      c.index == v && decide (c.epoch ≤ (getCurrentEpoch y.state).toNat)).map
        (Internal.chargePrice preset x.fork)).getD 0

/-- From Electra, the price of a departure charge is its amount. -/
theorem chargePrice_of_electra {f : Fork} (electra : .pectra ≤ f) (c : DepartureCharge) :
    Internal.chargePrice preset f c = c.amount := by
  simp [Internal.chargePrice, electra]

/-- Before Electra, the price of a departure charge is the cap. -/
theorem chargePrice_of_pre {f : Fork} (before : ¬ .pectra ≤ f) (c : DepartureCharge) :
    Internal.chargePrice preset f c = preset.MAX_EFFECTIVE_BALANCE.toNat := by
  simp [Internal.chargePrice, before]

/-- Whether a run has the key's departure charge, and the epoch rewards of the steps from it on.

The step with the charge counts too, since the key's epoch pass in it follows its exit.

Only steps starting at or before epoch `high + 1` contribute rewards. -/
def riseScan (v high : ℕ) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Bool × ℕ
  | _, .nil => (false, 0)
  | _, .snoc (middle := m) pre step =>
    let before := Internal.riseScan v high pre
    (before.1 || step.departureCharges.any (·.index == v),
      if (before.1 = true ∨ step.departureCharges.any (·.index == v) = true) ∧
          (getCurrentEpoch m.state).toNat ≤ high + 1 then
        before.2 + Internal.epochRewards v step
      else before.2)

/-- The key's rise on a run after its exit starts there.

It is one upward band for the rise of the effective balance beyond the key's epoch rewards.

It adds those rewards over the slot steps that come after the step with its departure charge.

It is 0 for a key whose exit does not start on the run. -/
def riseQ {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) : ℕ :=
  if (Internal.riseScan v high tail).1 = true then preset.upwardBand + (Internal.riseScan v high
    tail).2 else 0

/-! ### The keys that a run credits -/

/-- Net block credits to a key add across consecutive runs. -/
theorem netScan_append (v high : ℕ) {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (post : Run config checks m y) :
    Internal.netScan v high (pre.append post) = Internal.netScan v high pre + Internal.netScan v
      high post := by
  induction post with
  | nil => rfl
  | snoc post step ih =>
    change Internal.netScan v high ((pre.append post).snoc step) = _
    rw [Internal.netScan_snoc, Internal.netScan_snoc, ih]
    split <;> omega

/-- A key keeps its public key at its position along a run.

The run must not cross into PQ, whose upgrade rewrites the key of every validator. -/
private theorem key_persists {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (within : PqUncrossed x.fork y.fork)
    {i : ℕ} {w : Validator} (found : x.state.validators.data[i]? = some w) :
    ∃ w', y.state.validators.data[i]? = some w' ∧ w'.pubkey = w.pubkey :=
  validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps within).1 found

/-- A sync aggregate changes a position's balance only for a committee member or the proposer. -/
private theorem sync_moved_seat {f : Fork} {c t : BeaconState preset f}
    -- The fork is Altair or later.
    (altair : .altair ≤ f ∧ f < .pq)
    -- A sync aggregate.
    {aggregate : SyncAggregate preset}
    -- The sync aggregate applies to `c` and gives `t`.
    (synced : processSyncAggregate config checks c altair aggregate = .ok t)
    -- The registry and the balances of `t` have one entry for each validator.
    (matched : BalancesMatch t)
    -- A registry position.
    {i : ℕ}
    -- The aggregate changes the balance at that position.
    (moved : actualBalanceAt (⟨f, t⟩ : ForkedBeaconState preset) i ≠
      actualBalanceAt (⟨f, c⟩ : ForkedBeaconState preset) i) :
    -- Either its validator in `t` holds a seat of the current sync committee, which is kept.
    (∃ w, t.validators.data[i]? = some w ∧
      w.pubkey ∈ (t.currentSyncCommittee altair).value.pubkeys.toList) ∨
    -- Or the position is that of the proposer that `c` reads.
    ∃ proposer, getBeaconProposerIndex c = .ok proposer ∧ proposer.toNat = i ∧
      -- Its balance then rises.
      actualBalanceAt (⟨f, c⟩ : ForkedBeaconState preset) i <
        actualBalanceAt (⟨f, t⟩ : ForkedBeaconState preset) i := by
  obtain ⟨vals, comm⟩ := BlockLedger.processSyncAggregate_kept synced
  have sizes := sameSizes_processSyncAggregate synced
  have matchedC : BalancesMatch c := by
    unfold BalancesMatch at matched ⊢
    rw [← sizes.1, ← sizes.2]
    exact matched
  have inside : i < c.balances.data.size := by
    by_contra outside
    have missing : actualBalanceAt (⟨f, c⟩ : ForkedBeaconState preset) i = 0 := by
      simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt outside)]
    have outT : t.balances.data[i]? = none :=
      Array.getElem?_eq_none (by have := sizes.2; omega)
    have missingT : actualBalanceAt (⟨f, t⟩ : ForkedBeaconState preset) i = 0 := by
      simp [actualBalanceAt, outT]
    omega
  have insideV : i < c.validators.data.size := by
    unfold BalancesMatch at matchedC
    omega
  obtain ⟨w, found⟩ : ∃ w, c.validators.data[i]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideV⟩
  have foundT : t.validators.data[i]? = some w := by rw [vals]; exact found
  by_cases seat : w.pubkey ∈ (t.currentSyncCommittee altair).value.pubkeys.toList
  · exact .inl ⟨w, foundT, seat⟩
  refine .inr ?_
  have unseated : w.pubkey ∉ (c.currentSyncCommittee altair).value.pubkeys.toList := by
    rw [← congrFun comm altair]
    exact seat
  obtain ⟨reward, proposerReward, members, chosen, -, -, membersOk, signed, balances⟩ :=
    processSyncAggregate_balance synced
  have seatless : ∀ member ∈ (members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      member.1.toNat ≠ i := signers_elsewhere_of_unseated membersOk found unseated
  obtain ⟨b, held⟩ : ∃ b, c.balances.data[i]? = some b :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨final, atFinal, value⟩ := balances i b held
  have low := (syncRewards_bounds (reward := reward.toNat)
    (proposerReward := proposerReward.toNat) (index := i) (chosen := chosen) _ b.toNat).2
    (fun member inside _ => seatless member inside)
  rw [← value] at low
  simp only [actualBalanceAt, held, atFinal, Option.map_some, Option.getD_some] at moved ⊢
  by_cases signer : ∃ member ∈ (members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      member.2 = true ∧ chosen.toNat = i
  · obtain ⟨member, inside, signedBit, same⟩ := signer
    exact ⟨chosen, signed ⟨member, inside, signedBit⟩, same, by omega⟩
  · exfalso
    have high := (syncRewards_bounds (reward := reward.toNat)
      (proposerReward := proposerReward.toNat) (index := i) (chosen := chosen) _ b.toNat).1
      (fun member inside bit => ⟨seatless member inside,
        fun same => signer ⟨member, inside, bit, same⟩⟩)
    rw [← value] at high
    omega

/-- A sync aggregate lowers the balance of a position only if its key is in the committee. -/
private theorem sync_debit_seat {f : Fork} {c t : BeaconState preset f}
    -- The fork is Altair or later.
    (altair : .altair ≤ f ∧ f < .pq)
    -- A sync aggregate.
    {aggregate : SyncAggregate preset}
    -- The sync aggregate applies to `c` and gives `t`.
    (synced : processSyncAggregate config checks c altair aggregate = .ok t)
    -- The registry and the balances of `t` have one entry for each validator.
    (matched : BalancesMatch t)
    -- A registry position.
    {i : ℕ}
    -- The aggregate lowers the balance at that position.
    (lowered : actualBalanceAt (⟨f, t⟩ : ForkedBeaconState preset) i <
      actualBalanceAt (⟨f, c⟩ : ForkedBeaconState preset) i) :
    -- Its validator in `t` holds a seat of the current sync committee, which the aggregate keeps.
    ∃ w, t.validators.data[i]? = some w ∧
      w.pubkey ∈ (t.currentSyncCommittee altair).value.pubkeys.toList := by
  rcases sync_moved_seat altair synced matched (Nat.ne_of_lt lowered) with seat | ⟨_, _, _, risen⟩
  · exact seat
  · omega

/-- The events of a block's passes credit no key but the proposer, from the sources that matter.

None of them has a sync or consolidation source.

A rewards or slashings event credits only the proposer. -/
private def PassCredits (proposer : ℕ) (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, e.source ≠ .sync ∧ e.source ≠ .consolidations ∧
    ((e.source = .rewards ∨ e.source = .slashings) →
      ∀ i, proposer ≠ i → Internal.keyCredit i e = 0)

/-- A carried pass records nothing. -/
private theorem PassCredits.carry {f : Fork} {proposer : ℕ}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    {pre post : BalanceReplay preset f} (held : PassCredits proposer pre.2)
    (ok : carryBalance action pre = .ok post) : PassCredits proposer post.2 := by
  rw [(Internal.carryBalance_cases ok).2]
  exact held

/-- A recorded pass adds an event. -/
private theorem PassCredits.record {f : Fork} {proposer : ℕ} {source : BalanceSource}
    -- The limits and the action of the pass.
    {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    -- The replay before and after the pass.
    {pre post : BalanceReplay preset f}
    -- No earlier event is sync or consolidation, and rewards or slashings credit only the proposer.
    (held : PassCredits proposer pre.2)
    -- Recording the pass turns `pre` into `post`.
    (ok : recordBalance source limits action pre = .ok post)
    -- The source is not sync.
    (notSync : source ≠ .sync)
    -- The source is not consolidations.
    (notConsolidation : source ≠ .consolidations)
    -- A rewards or slashings pass raises the balance of no position but the proposer's.
    (lowered : (source = .rewards ∨ source = .slashings) → ∀ t, action pre.1 = .ok t →
      ∀ i, proposer ≠ i →
        actualBalanceAt (⟨f, t⟩ : ForkedBeaconState preset) i ≤
          actualBalanceAt (⟨f, pre.1⟩ : ForkedBeaconState preset) i) :
    -- The same holds for the events after the pass.
    PassCredits proposer post.2 := by
  obtain ⟨_, _, _, computed, events⟩ := recordBalance_single ok
  rw [events]
  intro e member
  rcases List.mem_append.mp member with old | new
  · exact held e old
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨notSync, notConsolidation, fun source i other =>
      Nat.sub_eq_zero_of_le (lowered source post.1 computed i other)⟩

/-- A pass that does not lower a balance, and keeps the sizes, does not raise it. -/
private theorem actualBalanceAt_le_of_down {f : Fork} {s u : BeaconState preset f}
    (sizes : SameSizes s u) {i : ℕ} (down : BalanceDown i s u) :
    actualBalanceAt (⟨f, u⟩ : ForkedBeaconState preset) i ≤
      actualBalanceAt (⟨f, s⟩ : ForkedBeaconState preset) i := by
  by_cases inside : i < s.balances.data.size
  · obtain ⟨b, held⟩ : ∃ b, s.balances.data[i]? = some b :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨later, found, le⟩ := down b held
    simp only [actualBalanceAt, held, found, Option.map_some, Option.getD_some]
    exact UInt64.le_iff_toNat_le.mp le
  · have outS : s.balances.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt inside)
    have outU : u.balances.data[i]? = none :=
      Array.getElem?_eq_none (by have := sizes.2; omega)
    simp [actualBalanceAt, outS, outU]

/-- The replay of a block ends with its sync pass, after passes that credit only its proposer. -/
private theorem blockReplay_proposer_credits {fork : Fork} {a t : BeaconState preset fork}
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- An execution engine, a block and a list of events.
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {events : List (BalanceEvent preset)}
    -- The replay of the block from `a` gives `t` and those events.
    (replay : blockBalanceReplay (config := config) (checks := checks) early engine a block =
      .ok (t, events)) :
    -- There are a state `c` before the sync pass, earlier events, an aggregate and two limits.
    ∃ (c : BeaconState preset fork) (rest : List (BalanceEvent preset))
      (altair : .altair ≤ fork ∧ fork < .pq)
      (aggregate : SyncAggregate preset) (credit debit : ℕ),
      -- The events are the earlier ones, then the sync event from `c` to `t`.
      events = rest ++ [{ source := .sync
                          before := ⟨fork, c⟩
                          after := ⟨fork, t⟩
                          creditLimit := credit
                          debitLimit := debit }] ∧
      -- The proposer that `c` reads is the block's proposer.
      getBeaconProposerIndex c = .ok block.proposerIndex ∧
      -- The sync aggregate applies to `c` and gives `t`.
      processSyncAggregate config checks c altair aggregate = .ok t ∧
      -- No earlier event is sync or consolidation; only the proposer gains by rewards or slashings.
      PassCredits block.proposerIndex.toNat rest ∧
      -- The proposer that `a` reads is the block's proposer too.
      getBeaconProposerIndex a = .ok block.proposerIndex := by
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  have normalized := replay
  unfold blockBalanceReplay at normalized
  -- Before Gloas the block holds its sync aggregate.
  have during : .altair ≤ fork ∧ fork < .pq := ⟨altair, Nat.lt_trans early (by decide)⟩
  simp only [during, and_self, ↓reduceDIte] at normalized
  simp only [← bind_assoc, DirectSafety.Apriori.Internal.except_dite_bind] at normalized
  simp only [bind_assoc] at normalized
  simp only [bind_ok_iff, ensure_ok_iff] at normalized
  obtain ⟨headed, headedOk, executed, executedOk, revealed, revealedOk, voted, votedOk, x1, x2, x3,
    x4, proposed, proposedOk, slashed, slashedOk, attested, attestedOk, deposited, depositedOk,
    exited, exitedOk, changed, changedOk, consolidated, requestsOk, syncOk⟩ := normalized
  -- The proposer of the block is read at the state before its operations.
  have headerOk : processBlockHeader a block = .ok headed.1 :=
    (Internal.carryBalance_cases headedOk).1
  -- Before Bellatrix no execution part runs, and the pair stays as the header leaves it.
  have executedRun : (∀ bellatrix : .bellatrix ≤ fork,
      processBlockExecution config checks engine headed.1 block.body bellatrix = .ok executed.1) ∧
      (fork < .bellatrix → executed = headed) := by
    by_cases bellatrix : .bellatrix ≤ fork
    · simp only [bellatrix, ↓reduceDIte] at executedOk
      obtain ⟨_, _, _, action, _⟩ := recordBalance_single executedOk
      exact ⟨fun _ => action, fun pre => absurd bellatrix (Nat.not_le_of_lt pre)⟩
    · simp only [bellatrix, ↓reduceDIte] at executedOk
      cases executedOk
      exact ⟨fun yes => absurd yes bellatrix, fun _ => rfl⟩
  -- Before Gloas no parent payload runs, and before Heze the vote runs.
  have input : OperationsInput config checks engine a block voted.1 :=
    .of_run
      { parented := a, parentedOk := fun gloas => absurd gloas notGloas,
        parentedBefore := fun _ => rfl, headed := headed.1, headedOk := headerOk,
        executed := executed.1, executedOk := executedRun.1,
        executedBefore := fun pre => by rw [executedRun.2 pre],
        revealed := revealed.1, revealedOk := (Internal.carryBalance_cases revealedOk).1,
        voted := voted.1,
        votedOk := fun _ => by
          simpa only [before, ↓reduceDIte] using (Internal.carryBalance_cases votedOk).1,
        votedSkipped := fun late => absurd before (Nat.not_lt_of_le late) }
  have read := (operationsInput_proposer apart input).1
  have pOk := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ proposedOk
  have sOk := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ slashedOk
  have aOk := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ attestedOk
  have dOk := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ depositedOk
  simp only [Array.foldlM_toList] at pOk sOk aOk dOk
  -- The remaining passes before the sync pass record no rewards or slashings.
  have later : ∀ {p : ℕ}, PassCredits p attested.2 → PassCredits p deposited.2 := fun {p} held =>
    foldlM_ok_invariant (fun q : BalanceReplay preset fork => PassCredits p q.2)
      (fun _ _ _ held ok => held.record ok (by decide) (by decide) fun h => absurd h (by decide))
      held depositedOk
  -- The operations apply the actions of the replay in order, so they keep that proposer.
  --
  -- From Electra the requests of the execution layer run last, and record only excess events.
  obtain ⟨operated, passesOn⟩ : processOperations config checks voted.1 block.body
      a.latestBlockHeader.slot = .ok consolidated.1 ∧
      ∀ {p : ℕ}, PassCredits p attested.2 → PassCredits p consolidated.2 := by
    by_cases electra : .pectra ≤ fork
    · simp only [electra, ↓reduceDIte, bind_ok_iff] at requestsOk
      obtain ⟨requested, requestedOk, withdrawn, withdrawnOk, consolidatedOk⟩ := requestsOk
      have cOk := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ consolidatedOk
      simp only [Array.foldlM_toList] at cOk
      refine ⟨?_, fun {p} held => ?_⟩
      · unfold processOperations
        simp only [notGloas, electra, ↓reduceDIte, bind_ok_iff, ensure_ok_iff,
          processExecutionRequests]
        exact ⟨x1, x2, x3, x4, proposed.1, pOk, slashed.1, sOk, attested.1, aOk, deposited.1, dOk,
          exited.1, (Internal.carryBalance_cases exitedOk).1, changed.1,
          (Internal.carryBalance_cases changedOk).1, requested.1,
          (Internal.carryBalance_cases requestedOk).1, withdrawn.1,
          (Internal.carryBalance_cases withdrawnOk).1, cOk⟩
      · exact foldlM_ok_invariant (fun q : BalanceReplay preset fork => PassCredits p q.2)
          (fun _ _ _ held ok =>
            held.record ok (by decide) (by decide) fun h => absurd h (by decide))
          ((((later held).carry exitedOk).carry changedOk).carry requestedOk |>.carry withdrawnOk)
          consolidatedOk
    · simp only [electra, ↓reduceDIte] at requestsOk
      cases requestsOk
      refine ⟨?_, fun held => ((later held).carry exitedOk).carry changedOk⟩
      unfold processOperations
      simp only [notGloas, electra, ↓reduceDIte, bind_ok_iff, ensure_ok_iff, bind_pure]
      exact ⟨x1, x2, x3, x4, proposed.1, pOk, slashed.1, sOk, attested.1, aOk, deposited.1, dOk,
        exited.1, (Internal.carryBalance_cases exitedOk).1,
        (Internal.carryBalance_cases changedOk).1⟩
  have link := (processOperations_proposer apart operated).1.trans read
  -- The passes before the operations record no credit but the proposer's.
  have base : PassCredits block.proposerIndex.toNat ([] : List (BalanceEvent preset)) :=
    fun e member => by simp at member
  have headedC := base.carry headedOk
  have executedC : PassCredits block.proposerIndex.toNat executed.2 := by
    split at executedOk
    · exact headedC.record executedOk (by decide) (by decide) fun h => absurd h (by decide)
    · cases executedOk
      exact headedC
  have start : PassCredits block.proposerIndex.toNat voted.2 :=
    (executedC.carry revealedOk).carry votedOk
  have step : ∀ {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (pre post : BalanceReplay preset fork), (source = .rewards ∨ source = .slashings) →
      (getBeaconProposerIndex pre.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat pre.2) →
      recordBalance source limits action pre = .ok post →
      (∀ s u, action s = .ok u → getBeaconProposerIndex s = .ok block.proposerIndex →
        SameSizes s u ∧ (∀ i, block.proposerIndex.toNat ≠ i → BalanceDown i s u) ∧
          getBeaconProposerIndex u = .ok block.proposerIndex) →
      getBeaconProposerIndex post.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat post.2 := by
    intro source limits action pre post src ⟨seen, held⟩ ok props
    obtain ⟨_, _, _, actionOk, _⟩ := recordBalance_single ok
    obtain ⟨-, -, kept⟩ := props _ _ actionOk seen
    refine ⟨kept, held.record ok ?_ ?_ fun _ u computed i other => ?_⟩
    · rcases src with rfl | rfl <;> decide
    · rcases src with rfl | rfl <;> decide
    · obtain ⟨sizes, down, -⟩ := props _ _ computed seen
      exact actualBalanceAt_le_of_down sizes (down i other)
  have away : block.proposerIndex.toNat ≠ block.proposerIndex.toNat + 1 := by omega
  have proposedR := foldlM_ok_invariant (fun p : BalanceReplay preset fork =>
      getBeaconProposerIndex p.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat p.2)
    (fun pre _ post held ok => step pre post (Or.inr rfl) held ok fun s u c r =>
      ⟨sameSizes_processProposerSlashing c,
        fun i other => (processProposerSlashing_balanceDown apart c r other).1,
        ((processProposerSlashing_balanceDown apart c r away).2).trans r⟩)
    ⟨read, start⟩ proposedOk
  have slashedR := foldlM_ok_invariant (fun p : BalanceReplay preset fork =>
      getBeaconProposerIndex p.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat p.2)
    (fun pre _ post held ok => step pre post (Or.inr rfl) held ok fun s u c r =>
      ⟨sameSizes_processAttesterSlashing c,
        fun i other => (processAttesterSlashing_balanceDown apart c r other).1,
        ((processAttesterSlashing_balanceDown apart c r away).2).trans r⟩)
    proposedR slashedOk
  have attestedR := foldlM_ok_invariant (fun p : BalanceReplay preset fork =>
      getBeaconProposerIndex p.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat p.2)
    (fun pre _ post held ok => step pre post (Or.inl rfl) held ok fun s u c r =>
      ⟨sameSizes_processAttestation c,
        fun i other => (processAttestation_balanceDown apart c r other).1,
        ((processAttestation_balanceDown apart c r away).2).trans r⟩)
    slashedR attestedOk
  have consolidatedC := passesOn attestedR.2
  obtain ⟨credit, debit, _, synced, events⟩ := recordBalance_single syncOk
  exact ⟨consolidated.1, consolidated.2, during, _, credit, debit, events, link, synced,
    consolidatedC, processBlockHeader_proposer headerOk⟩

/-- From Gloas, a block replay ends with its sync pass, after passes crediting only the proposer. -/
private theorem gloasBlockReplay_proposer_credits {fork : Fork} {a t : BeaconState preset fork}
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- An execution engine, a block and a list of events.
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {events : List (BalanceEvent preset)}
    -- The replay from `a`, parent payload first with excess events only, gives `t` and the events.
    (replay : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine a block =
      .ok (t, events)) :
    -- There are a state `c` before the sync pass, earlier events, an aggregate and two limits.
    (∃ (c : BeaconState preset fork) (rest : List (BalanceEvent preset))
      (altair : .altair ≤ fork ∧ fork < .pq)
      (aggregate : SyncAggregate preset) (credit debit : ℕ),
      -- The events are the earlier ones, then the sync event from `c` to `t`.
      events = rest ++ [{ source := .sync
                          before := ⟨fork, c⟩
                          after := ⟨fork, t⟩
                          creditLimit := credit
                          debitLimit := debit }] ∧
      -- The proposer that `c` reads is the block's proposer.
      getBeaconProposerIndex c = .ok block.proposerIndex ∧
      -- The sync aggregate applies to `c` and gives `t`.
      processSyncAggregate config checks c altair aggregate = .ok t ∧
      -- No earlier event is sync or consolidation; only the proposer gains by rewards or slashings.
      PassCredits block.proposerIndex.toNat rest ∧
      getBeaconProposerIndex a = .ok block.proposerIndex) ∨
    (.pq ≤ fork ∧ PassCredits block.proposerIndex.toNat events ∧
      -- The proposer that `a` reads is the block's proposer too.
      getBeaconProposerIndex a = .ok block.proposerIndex) := by
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) gloas
  -- From Fulu the proposer is read from the slot and the lookahead, which these steps keep.
  have keep : ∀ {s u : BeaconState preset fork}, PayloadInputs s u →
      getBeaconProposerIndex u = getBeaconProposerIndex s := fun kept => by
    simp only [getBeaconProposerIndex, fulu, ↓reduceDIte, kept.slot, kept.proposerLookahead]
  have normalized := replay
  unfold gloasBlockBalanceReplay at normalized
  obtain ⟨paid, paidOk, rest⟩ := bind_ok_iff.mp normalized
  have parented := parentBalanceReplay_parent paidOk
  -- The payload of the parent records only excess events.
  have paidC : PassCredits block.proposerIndex.toNat paid.2 := fun e member => by
    rcases parentBalanceReplay_sources paidOk e member with old | excess
    · cases old
    · rw [excess]
      exact ⟨by decide, by decide, fun h => absurd h (by decide)⟩
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp rest
  have headerOk : processBlockHeader paid.1 block = .ok headed.1 :=
    (Internal.carryBalance_cases headedOk).1
  obtain ⟨withdrawn, withdrawnOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨_, _, _, executedOk, _⟩ := recordBalance_single withdrawnOk
  obtain ⟨revealed, revealedOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨voted, votedOk, rest⟩ := bind_ok_iff.mp rest
  -- The vote on the deposit contract runs only before Heze, and records nothing.
  have revealedC := ((paidC.carry headedOk).record withdrawnOk (by decide) (by decide)
    fun h => absurd h (by decide)).carry revealedOk
  have votedRun : (∀ early : fork < .hegota,
      processEth1Data early revealed.1 block.body = .ok voted.1) ∧
      (.hegota ≤ fork → voted.1 = revealed.1) ∧
      PassCredits block.proposerIndex.toNat voted.2 := by
    by_cases early : fork < .hegota
    · simp only [early, ↓reduceDIte] at votedOk
      exact ⟨fun _ => (Internal.carryBalance_cases votedOk).1,
        fun late => absurd early (Nat.not_lt_of_le late), revealedC.carry votedOk⟩
    · simp only [early, ↓reduceDIte] at votedOk
      cases votedOk
      exact ⟨fun yes => absurd yes early, fun _ => rfl, revealedC⟩
  have input : OperationsInput config checks engine a block voted.1 :=
    .of_run
      { parented := paid.1, parentedOk := fun _ => parented,
        parentedBefore := fun pre => absurd gloas (Nat.not_le_of_lt pre),
        headed := headed.1, headedOk := headerOk,
        executed := withdrawn.1, executedOk := fun _ => executedOk,
        executedBefore := fun pre =>
          absurd (Nat.le_trans (by decide) gloas) (Nat.not_le_of_lt pre),
        revealed := revealed.1, revealedOk := (Internal.carryBalance_cases revealedOk).1,
        voted := voted.1, votedOk := votedRun.1, votedSkipped := votedRun.2.1 }
  have read := (operationsInput_proposer apart input).1
  obtain ⟨proposed, proposedOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨slashed, slashedOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨attested, attestedOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨exited, exitedOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨changed, changedOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨present, presentOk, syncOk⟩ := bind_ok_iff.mp rest
  have step : ∀ {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (pre post : BalanceReplay preset fork), (source = .rewards ∨ source = .slashings) →
      (getBeaconProposerIndex pre.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat pre.2) →
      recordBalance source limits action pre = .ok post →
      (∀ s u, action s = .ok u → getBeaconProposerIndex s = .ok block.proposerIndex →
        SameSizes s u ∧ (∀ i, block.proposerIndex.toNat ≠ i → BalanceDown i s u) ∧
          getBeaconProposerIndex u = .ok block.proposerIndex) →
      getBeaconProposerIndex post.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat post.2 := by
    intro source limits action pre post src ⟨seen, held⟩ ok props
    obtain ⟨_, _, _, actionOk, _⟩ := recordBalance_single ok
    obtain ⟨-, -, kept⟩ := props _ _ actionOk seen
    refine ⟨kept, held.record ok ?_ ?_ fun _ u computed i other => ?_⟩
    · rcases src with rfl | rfl <;> decide
    · rcases src with rfl | rfl <;> decide
    · obtain ⟨sizes, down, -⟩ := props _ _ computed seen
      exact actualBalanceAt_le_of_down sizes (down i other)
  have away : block.proposerIndex.toNat ≠ block.proposerIndex.toNat + 1 := by omega
  have proposedR := foldlM_ok_invariant (fun p : BalanceReplay preset fork =>
      getBeaconProposerIndex p.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat p.2)
    (fun pre _ post held ok => step pre post (Or.inr rfl) held ok fun s u c r =>
      ⟨sameSizes_processProposerSlashing c,
        fun i other => (processProposerSlashing_balanceDown apart c r other).1,
        ((processProposerSlashing_balanceDown apart c r away).2).trans r⟩)
    ⟨read, votedRun.2.2⟩ proposedOk
  have slashedR := foldlM_ok_invariant (fun p : BalanceReplay preset fork =>
      getBeaconProposerIndex p.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat p.2)
    (fun pre _ post held ok => step pre post (Or.inr rfl) held ok fun s u c r =>
      ⟨sameSizes_processAttesterSlashing c,
        fun i other => (processAttesterSlashing_balanceDown apart c r other).1,
        ((processAttesterSlashing_balanceDown apart c r away).2).trans r⟩)
    proposedR slashedOk
  have attestedR := foldlM_ok_invariant (fun p : BalanceReplay preset fork =>
      getBeaconProposerIndex p.1 = .ok block.proposerIndex ∧
        PassCredits block.proposerIndex.toNat p.2)
    (fun pre _ post held ok => step pre post (Or.inl rfl) held ok fun s u c r =>
      ⟨sameSizes_processAttestation c,
        fun i other => (processAttestation_balanceDown apart c r other).1,
        ((processAttestation_balanceDown apart c r away).2).trans r⟩)
    slashedR attestedOk
  -- The exits, the changes of credentials and the payload attestations keep the proposer.
  have exitedState := (Internal.carryBalance_cases exitedOk).1
  rw [← Array.foldlM_toList] at exitedState
  have exitedKept : PayloadInputs attested.1 exited.1 :=
    PayloadInputs.foldlM (fun _ _ _ ok => payloadInputsLaws.processVoluntaryExit ok) exitedState
  have changedKept : PayloadInputs exited.1 changed.1 :=
    processBlsToExecutionChanges_step_of PayloadInputs PayloadInputs.refl
      (fun one two => one.trans two) (fun ok => payloadInputsLaws.processBlsToExecutionChange ok)
      (Internal.carryBalance_cases changedOk).1
  have presentState := (Internal.carryBalance_cases presentOk).1
  rw [← Array.foldlM_toList] at presentState
  have presentKept : PayloadInputs changed.1 present.1 :=
    PayloadInputs.foldlM (fun _ _ _ ok => by
      rw [processPayloadAttestation_eq ok]
      exact PayloadInputs.refl _) presentState
  have link : getBeaconProposerIndex present.1 = .ok block.proposerIndex := by
    rw [keep presentKept, keep changedKept, keep exitedKept]
    exact attestedR.1
  have passed := ((attestedR.2.carry exitedOk).carry changedOk).carry presentOk
  have header : getBeaconProposerIndex a = .ok block.proposerIndex :=
    (getBeaconProposerIndex_processParentExecutionPayload parented).symm.trans
      (processBlockHeader_proposer headerOk)
  by_cases beforePq : fork < .pq
  · -- Before PQ the sync pass follows the operations.
    rw [dite_eq_left beforePq] at syncOk
    obtain ⟨credit, debit, _, synced, events⟩ := recordBalance_single syncOk
    exact .inl ⟨present.1, present.2, _, _, credit, debit, events, link, synced, passed, header⟩
  · -- From PQ nothing follows the operations.
    simp only [beforePq, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at syncOk
    subst syncOk
    exact .inr ⟨Nat.le_of_not_lt beforePq, passed, header⟩

/-- From Altair, a block step ends with its sync pass, after passes crediting only the proposer. -/
private theorem blockStep_proposer_credits {fork : Fork} {a t : BeaconState preset fork}
    -- An execution engine and a signed block.
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at `a`.
    {due : upgradeDue config ⟨fork, a⟩ = false}
    -- The block applies to `a` and gives `t`.
    {ok : applySignedBlock config checks engine a signed true = .ok t}
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Altair or later, Gloas and after included.
    (altair : .altair ≤ fork)
    -- A list of events.
    {events : List (BalanceEvent preset)}
    -- The replay of the block step records those events.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    -- There are a state `c` before the sync pass, earlier events, an aggregate and two limits.
    (∃ (c : BeaconState preset fork) (rest : List (BalanceEvent preset))
      (altair : .altair ≤ fork ∧ fork < .pq)
      (aggregate : SyncAggregate preset) (credit debit : ℕ),
      -- The events are the earlier ones, then the sync event from `c` to `t`.
      events = rest ++ [{ source := .sync
                          before := ⟨fork, c⟩
                          after := ⟨fork, t⟩
                          creditLimit := credit
                          debitLimit := debit }] ∧
      -- The proposer that `c` reads is the block's proposer.
      getBeaconProposerIndex c = .ok signed.message.proposerIndex ∧
      -- The sync aggregate applies to `c` and gives `t`.
      processSyncAggregate config checks c altair aggregate = .ok t ∧
      -- No earlier event is sync or consolidation; only the proposer gains by rewards or slashings.
      PassCredits signed.message.proposerIndex.toNat rest ∧
      getBeaconProposerIndex a = .ok signed.message.proposerIndex) ∨
    (.pq ≤ fork ∧ PassCredits signed.message.proposerIndex.toNat events ∧
      -- The proposer that `a` reads is the block's proposer too.
      getBeaconProposerIndex a = .ok signed.message.proposerIndex) := by
  by_cases early : fork < .glamsterdam
  · exact .inl
      (blockReplay_proposer_credits apart altair early (Step.balanceEvents_block early replayed))
  · exact gloasBlockReplay_proposer_credits apart (Nat.le_of_not_lt early)
      (Step.balanceEvents_block_gloas (Nat.le_of_not_lt early) replayed)

/-- Each positive non-deposit key credit in the replay is the proposer's or a sync credit. -/
theorem block_gross_keys {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The states before and after a block, its execution engine and the signed block.
    {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f}
    -- No fork upgrade is due at the state before the block.
    {due : upgradeDue config ⟨f, s⟩ = false}
    -- The block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The state before the block is reached by a run from `g`.
    (shared : Run config checks g ⟨f, s⟩)
    -- The fork is Altair or later.
    (altair : .altair ≤ f)
    -- A list of events.
    {events : List (BalanceEvent preset)}
    -- The replay of the block step records those events.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    -- Each key of `K` is the proposer that `s` reads.
    ∃ K : Finset ℕ, K.card ≤ 1 ∧ (∀ k ∈ K, ∃ p, getBeaconProposerIndex s = .ok p ∧ p.toNat = k) ∧
      -- Take a positive credit of a key in an event outside deposits.
      ∀ e ∈ events, e.source ≠ .deposits → ∀ i, 0 < Internal.keyCredit i e →
      i ∈ K ∨ (e.source = .sync ∧
        -- The key is in `K`, or the event is sync and the key holds a seat of the committee in `t`.
        ∃ altair : .altair ≤ f ∧ f < .pq, ∃ w, t.validators.data[i]? = some w ∧
        w.pubkey ∈ (t.currentSyncCommittee altair).value.pubkeys.toList) := by
  have split := blockStep_proposer_credits apart altair replayed
  have bounded := step_events_bounded shared genesis (Step.block engine signed due ok)
    replayed
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  have matchedT : BalancesMatch run.result :=
    (frame_processBlock run.processedOk).balancesMatch
      (run_justified_separated shared genesis).1.balancesMatch
  -- An event of a pass, other than a deposit, credits no key but the proposer.
  have onPass : ∀ e ∈ events, e.source ≠ .deposits → ∀ i, 0 < Internal.keyCredit i e →
      PassCredits signed.message.proposerIndex.toNat [e] →
        i ∈ ({signed.message.proposerIndex.toNat} : Finset ℕ) := by
    intro e member notDeposit i positive pass
    obtain ⟨notSync, notConsolidation, only⟩ := pass e (List.mem_singleton_self e)
    refine Finset.mem_singleton.mpr ?_
    by_contra other
    by_cases credited : e.source = .rewards ∨ e.source = .slashings
    · have := only credited i fun same => other same.symm
      omega
    · have each := block_event_credit shared genesis i replayed bounded e member
      have noRewards : ¬ (e.source = .rewards ∨ e.source = .consolidations) := by
        rintro (h | h)
        · exact credited (.inl h)
        · exact notConsolidation h
      have noSync : Internal.syncCredit i e = 0 := by simp [Internal.syncCredit, notSync]
      have noSlash : ¬ e.source = .slashings := fun h => credited (.inr h)
      simp only [noRewards, noSlash, noSync, notDeposit, ↓reduceIte] at each
      omega
  rcases split with
    -- Deposits are left out, since before Electra they credit their key at once.
    ⟨c, rest, altair, aggregate, credit, debit, split, read, synced, passes, header⟩ |
      ⟨-, passes, header⟩
  -- The set holds the proposer, whose sync credit may count here.
  · refine ⟨{signed.message.proposerIndex.toNat}, by simp,
      fun k hk => ⟨_, header, (Finset.mem_singleton.mp hk).symm⟩,
      fun e member notDeposit i positive => ?_⟩
    have member' := member
    rw [split] at member'
    rcases List.mem_append.mp member' with inRest | inSync
    · exact .inl (onPass e member notDeposit i positive fun _ one => by
        obtain rfl := List.mem_singleton.mp one
        exact passes _ inRest)
    · obtain rfl := List.mem_singleton.mp inSync
      simp only [Internal.keyCredit] at positive
      rcases sync_moved_seat (i := i) altair synced matchedT (by omega) with
        h | ⟨_, found, same, -⟩
      · exact .inr ⟨rfl, altair, h⟩
      · exact .inl (Finset.mem_singleton.mpr (by rw [read] at found; cases found; exact same.symm))
  · -- From PQ every event is a pass that credits only the proposer.
    exact ⟨{signed.message.proposerIndex.toNat}, by simp,
      fun k hk => ⟨_, header, (Finset.mem_singleton.mp hk).symm⟩,
      fun e member notDeposit i positive => .inl (onPass e member notDeposit i positive
        fun _ one => by
          obtain rfl := List.mem_singleton.mp one
          exact passes _ member)⟩

/-- Positive reward, slashing or sync credit in the block step has one of two recipients. -/
theorem block_step_gross_keys {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The states before and after a block, its execution engine and the signed block.
    {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f}
    -- No fork upgrade is due at the state before the block.
    {due : upgradeDue config ⟨f, s⟩ = false}
    -- The block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The state before the block is reached by a run from `g`.
    (shared : Run config checks g ⟨f, s⟩)
    -- The fork is Altair or later.
    (altair : .altair ≤ f) :
    -- Each key of `K` is the proposer that `s` reads.
    ∃ K : Finset ℕ, K.card ≤ 1 ∧ (∀ k ∈ K, ∃ p, getBeaconProposerIndex s = .ok p ∧ p.toNat = k) ∧
      -- Take a key that the block step credits by rewards, slashings or sync.
      ∀ i, 0 < Internal.stepCredit
        (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ => false) i
        (Step.block engine signed due ok) →
      -- The key is in `K`, or it holds a seat of the current sync committee in `t`.
      i ∈ K ∨ ∃ altair : .altair ≤ f ∧ f < .pq, ∃ w, t.validators.data[i]? = some w ∧
        w.pubkey ∈ (t.currentSyncCommittee altair).value.pubkeys.toList := by
  cases replayed : (Step.block engine signed due ok).balanceEvents with
  | error _ =>
    exact ⟨∅, by simp, by simp, fun i pos => by simp [Internal.stepCredit, replayed,
      Except.toOption] at pos⟩
  | ok events =>
    obtain ⟨K, card, proposers, keys⟩ := Internal.block_gross_keys genesis apart shared altair
      replayed
    refine ⟨K, card, proposers, fun i pos => ?_⟩
    simp only [Internal.stepCredit, replayed, Except.toOption, Option.getD_some] at pos
    by_contra none
    refine absurd (List.sum_eq_zero fun x member => ?_) (Nat.pos_iff_ne_zero.mp pos)
    obtain ⟨e, inFilter, rfl⟩ := List.mem_map.mp member
    obtain ⟨inEvents, selected⟩ := List.mem_filter.mp inFilter
    refine Nat.eq_zero_of_not_pos fun positive => none ?_
    have notDeposit : e.source ≠ .deposits := fun deposit => by
      simp [deposit] at selected
    rcases keys e inEvents notDeposit i positive with inK | ⟨-, altair, seat⟩
    · exact .inl inK
    · exact .inr ⟨altair, seat⟩

/-- A list of at most one element has equal members. -/
private theorem list_eq_of_length_le_one {α : Type} {L : List α} (short : L.length ≤ 1) {a b : α}
    (ha : a ∈ L) (hb : b ∈ L) : a = b := by
  cases L with
  | nil => simp at ha
  | cons c rest =>
    cases rest with
    | nil =>
      rw [List.mem_singleton] at ha hb
      rw [ha, hb]
    | cons d rest => exact absurd short (by simp)

/-- The bound on the deposits that can raise a key before its slashing is within its scans.

From Electra, the deposit is a block's, read by the block-deposit scan, or an epoch pass's.

The scans read the deposit events of the replay, which reads the same steps.

Before Electra, the cut block deposits are within the block-deposit scan. -/
theorem depPreAt_le_scan
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    (i : ℕ) :
    Internal.depPreAt tailC highC eventsC i ≤
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i highC tailC) +
        Internal.topUpScan tailC highC i := by
  by_cases electra : .pectra ≤ fork
  swap
  · rw [Internal.depPreAt_pre tailC (Nat.lt_of_not_le electra)]
    exact (min_le_left _ _).trans (Nat.le_add_left _ _)
  rw [Internal.depPreAt_of_electra tailC electra]
  -- The credits of the deposit events of the replay are at most the scan of both kinds of step.
  obtain ⟨-, reads⟩ := Internal.creditScan_bounds (∅ : Finset ℕ) id
    (fun s => decide (s = .deposits)) (fun s => decide (s = .deposits)) highC (fun _ => 0) tailC
    replayedC (fun _ _ _ => by simp)
  have all := reads fork (fun s => decide (s = .deposits)) (.inl fun _ h => h) (.inl fun _ h => h)
    (Nat.le_refl _) i
  -- That scan splits into the block deposits and the deposits of the epoch passes.
  have split := Internal.creditScan_or (fun s => decide (s = .deposits))
    (fun s => decide (s = .deposits)) (fun s => decide (s = .deposits)) (fun _ => false)
    (fun _ => false) (fun s => decide (s = .deposits)) (fun s => by simp) (fun s => by simp)
    (fun s => by simp) (fun s => by simp) i highC tailC
  -- The deposits that `depPre` reads are some of the deposit events.
  have le : Internal.depPre eventsC i ≤
      ((eventsC.filter fun e => decide (e.source = .deposits)).map (Internal.keyCredit i)).sum :=
    (((List.monotone_filter_right eventsC fun e chosen => by
      simp only [decide_eq_true_eq] at chosen ⊢
      exact chosen.1).map (Internal.keyCredit i)).sum_le_sum fun _ _ => Nat.zero_le _)
  beta_reduce at all
  unfold Internal.topUpScan
  omega

/-- A new validator changes the balance at one position at most. -/
private theorem addValidatorToRegistry_one_key {f : Fork} {s t : BeaconState preset f}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s pubkey credentials amount extras = .ok t) :
    ∃ k : ℕ, ∀ i, i ≠ k → t.balances.data[i]? = s.balances.data[i]? := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok ok
  exact ⟨run.position, fun i ne => by
    rw [run.balancesOk, ite_eq_right_of_eq_false _ _ (eq_false ne)]⟩

/-- Before Electra, a block deposit raises the balance at one position at most. -/
private theorem processDeposit_one_key {f : Fork} {before : f < .hegota}
    {s t : BeaconState preset f} {dep : Deposit} (early : f < .pectra)
    (ok : processDeposit config checks before s dep = .ok t) :
    ∃ k : ℕ, ∀ i, i ≠ k → actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i := by
  obtain ⟨-, -, next, -, applied⟩ := processDeposit_ok ok
  have same (i : ℕ) : actualBalanceAt ⟨f, { s with eth1DepositIndex := fun _ => next }⟩ i =
      actualBalanceAt ⟨f, s⟩ i := rfl
  rcases applyDeposit_cases applied with rfl | ⟨electra, -⟩ | ⟨-, pending⟩
  · exact ⟨0, fun i _ => le_of_eq (same i)⟩
  · exact absurd (Nat.lt_of_lt_of_le early electra) (Nat.lt_irrefl _)
  · rcases applyPendingDeposit_cases pending with rfl | ⟨index, raised⟩ | ⟨-, added⟩
    · exact ⟨0, fun i _ => le_of_eq (same i)⟩
    · refine ⟨index.toNat, fun i ne => ?_⟩
      rw [actualBalanceAt_increaseBalance raised i, same i,
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm ne))]
      omega
    · obtain ⟨k, kept⟩ := addValidatorToRegistry_one_key added
      refine ⟨k, fun i ne => le_of_eq ?_⟩
      rw [← same i]
      simp only [actualBalanceAt, kept i ne]

/-- Before Electra, each deposit of a fold adds at most one credited key. -/
private theorem depositFold_keys {f : Fork}
    -- The fork is before Heze.
    {before : f < .hegota}
    -- The fork is before Electra.
    (early : f < .pectra)
    -- The limits of each deposit.
    (limits : Deposit → BeaconState preset f → Except TransitionError (Nat × Nat))
    -- The deposits, the replay before and after the fold, and a set `D` of keys.
    (deposits : List Deposit) (p q : BalanceReplay preset f) (D : Finset ℕ)
    -- Each key that a deposits event of `p` credits is in `D`.
    (held : ∀ e ∈ p.2, e.source = .deposits → ∀ i, 0 < keyCredit i e → i ∈ D)
    -- The fold of the recorded deposit passes turns `p` into `q`.
    (ok : deposits.foldlM (fun pre dep => recordBalance .deposits (limits dep)
      (processDeposit config checks before · dep) pre) p = .ok q) :
    -- There is a set `D'` of at most the size of `D` plus the number of deposits.
    ∃ D' : Finset ℕ, D'.card ≤ D.card + deposits.length ∧
      -- Each key that a deposits event of `q` credits is in `D'`.
      ∀ e ∈ q.2, e.source = .deposits → ∀ i, 0 < keyCredit i e → i ∈ D' := by
  classical
  induction deposits generalizing p D with
  | nil =>
    cases ok
    exact ⟨D, by simp, held⟩
  | cons dep rest ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, ok⟩ := ok
    obtain ⟨credit, debit, -, actionOk, events⟩ := recordBalance_single (prior := p.2)
      (s := p.1) (t := middle.1) (events := middle.2) first
    obtain ⟨k, others⟩ := processDeposit_one_key early actionOk
    obtain ⟨D', card, mem⟩ := ih middle (insert k D) (fun e member dep i pos => by
      rw [events] at member
      rcases List.mem_append.mp member with old | new
      · exact Finset.mem_insert_of_mem (held e old dep i pos)
      · obtain rfl := List.mem_singleton.mp new
        by_contra outside
        have := others i (fun same => outside (same ▸ Finset.mem_insert_self _ _))
        unfold keyCredit at pos
        simp only at pos
        omega) ok
    refine ⟨D', ?_, mem⟩
    have := Finset.card_insert_le k D
    simp only [List.length_cons]
    omega

/-- Before Electra, the deposit events of a block replay credit at most `MAX_DEPOSITS` keys. -/
private theorem blockReplay_deposit_keys_pre {f : Fork} (pre : f < .pectra)
    (early : f < .glamsterdam) (engine : ExecutionEngine preset f) (s : BeaconState preset f)
    (block : BeaconBlock preset f) {post : BalanceReplay preset f}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) :
    ∃ D : Finset ℕ, D.card ≤ preset.MAX_DEPOSITS.toNat ∧
      ∀ e ∈ post.2, e.source = .deposits → ∀ i, 0 < keyCredit i e → i ∈ D := by
  classical
  -- The keys that the deposit events of a list credit lie in a set.
  let Held (D : Finset ℕ) (l : List (BalanceEvent preset)) : Prop :=
    ∀ e ∈ l, e.source = .deposits → ∀ i, 0 < keyCredit i e → i ∈ D
  have carry {D : Finset ℕ} {pre post : BalanceReplay preset f}
      {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
      (initial : Held D pre.2) (ok : carryBalance action pre = .ok post) : Held D post.2 := by
    rw [(carryBalance_cases ok).2]
    exact initial
  have record {D : Finset ℕ} {pre post : BalanceReplay preset f} {source : BalanceSource}
      {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
      (notDeposit : source ≠ .deposits)
      (initial : Held D pre.2) (ok : recordBalance source limits action pre = .ok post) :
      Held D post.2 := by
    obtain ⟨credit, debit, -, -, events⟩ := recordBalance_single (prior := pre.2)
      (s := pre.1) (t := post.1) (events := post.2) ok
    intro e member dep
    rw [events] at member
    rcases List.mem_append.mp member with old | new
    · exact initial e old dep
    · exact (notDeposit ((congrArg BalanceEvent.source (List.mem_singleton.mp new)).symm.trans
        dep)).elim
  have notElectra : ¬ .pectra ≤ f := Nat.not_le_of_lt pre
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp ok
  have headedHeld : Held ∅ headed.2 := carry (fun e h => by simp at h) headedOk
  by_cases bellatrix : .bellatrix ≤ f
  all_goals simp only [bellatrix, notElectra, ↓reduceDIte, bind_ok_iff, pure_bind] at rest
  case' pos =>
    obtain ⟨executed, executedOk, rest⟩ := rest
    replace headedHeld := record (by decide) headedHeld executedOk
    clear executedOk
  all_goals
    obtain ⟨randao, randaoOk, voted, votedOk, expected, -, -, -, proposed, proposedOk,
      attested, attestedOk, rewarded, rewardedOk, deposited, depositOk, exited, exitOk,
      changed, changedOk, rest⟩ := rest
    have votedHeld := carry (carry headedHeld randaoOk) votedOk
    have proposedHeld := foldlM_ok_invariant (fun p => Held ∅ p.2)
      (fun _ _ _ h ok => record (by decide) h ok) votedHeld proposedOk
    have attestedHeld := foldlM_ok_invariant (fun p => Held ∅ p.2)
      (fun _ _ _ h ok => record (by decide) h ok) proposedHeld attestedOk
    have rewardedHeld := foldlM_ok_invariant (fun p => Held ∅ p.2)
      (fun _ _ _ h ok => record (by decide) h ok) attestedHeld rewardedOk
    obtain ⟨D, card, depositedHeld⟩ :=
      depositFold_keys pre _ _ _ _ ∅ rewardedHeld depositOk
    have changedHeld := carry (carry depositedHeld exitOk) changedOk
    refine ⟨D, ?_, ?_⟩
    · have bound := (block.body.deposits (Nat.lt_trans early (by decide))).size_le early
      simp only [Finset.card_empty, Array.length_toList, Nat.zero_add] at card
      omega
    · split at rest
      · exact record (by decide) changedHeld rest
      · cases rest
        exact changedHeld

/-- A slot step credits nothing when no slot source counts. -/
private theorem stepCredit_slot_none (blockP : BalanceSource → Bool) (i : ℕ)
    {x y : ForkedBeaconState preset} (across : advanceSlotAcross config checks x = .ok y) :
    stepCredit blockP (fun _ => false) i (Step.slot across : Step config checks x y) = 0 := by
  show ((((Step.slot (config := config) (checks := checks) across).balanceEvents.toOption.getD
    []).filter ((fun _ => false) ·.source)).map (keyCredit i)).sum = 0
  rw [List.filter_eq_nil_iff.mpr (fun a _ => by simp)]
  rfl

/-- Before Electra, the keys that one step credits by block deposits are at most `MAX_DEPOSITS`.

A block applies at most `MAX_DEPOSITS` deposits, and each credits at most one key.

A slot step credits nothing here, since no slot source counts. -/
theorem step_block_deposit_keys_pre {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (before : y.fork < .pectra) :
    ∃ D : Finset ℕ, D.card ≤ preset.MAX_DEPOSITS.toNat ∧
      ∀ i, 0 < Internal.stepCredit (fun s => decide (s = .deposits)) (fun _ => false) i step →
        i ∈ D := by
  classical
  cases step with
  | slot across =>
    refine ⟨∅, by simp, fun i here => ?_⟩
    have := Internal.stepCredit_slot_none (fun s => decide (s = .deposits)) i across
    omega
  | @block f s t engine signed due ok =>
    have early : f < .glamsterdam := Nat.lt_trans before (by decide)
    cases replayed : (Step.block engine signed due ok : Step config checks _ _).balanceEvents with
    | error =>
      refine ⟨∅, by simp, fun i here => ?_⟩
      exfalso
      revert here
      show ¬ 0 < (((Except.toOption (Step.block (config := config) (checks := checks) engine
        signed due ok).balanceEvents).getD []).filter _ |>.map _).sum
      rw [replayed]
      simp [Except.toOption]
    | ok events =>
      obtain ⟨D, card, held⟩ := Internal.blockReplay_deposit_keys_pre before early engine _ _
        (Step.balanceEvents_block early replayed)
      refine ⟨D, card, fun i here => ?_⟩
      by_contra outside
      revert here
      show ¬ 0 < (((Except.toOption (Step.block (config := config) (checks := checks) engine
        signed due ok).balanceEvents).getD []).filter _ |>.map _).sum
      rw [replayed]
      simp only [Except.toOption, Option.getD_some]
      refine Nat.not_lt_zero _ ∘ (Nat.le_zero.mpr (List.sum_eq_zero fun _ member => ?_)).trans_lt'
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨mem, test⟩ := List.mem_filter.mp inside
      exact Nat.eq_zero_of_not_pos fun p => outside (held e mem (by simpa using test) i p)

/-- Before Electra, the keys that a run's blocks credit by deposits are `MAX_DEPOSITS` a block.

The scan counts only the steps that start by epoch `high + 1`.

The block count is that of the whole run. -/
theorem run_block_deposit_keys_pre {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (before : y.fork < .pectra) (high : ℕ) :
    ∃ D : Finset ℕ, D.card ≤ preset.MAX_DEPOSITS.toNat * tail.blockCount ∧
      ∀ i, 0 < Internal.creditScan (fun s => decide (s = .deposits)) (fun _ => false) i high
        tail → i ∈ D := by
  classical
  induction tail with
  | nil => exact ⟨∅, by simp, fun i pos => (Nat.lt_irrefl 0 pos).elim⟩
  | @snoc u l pre step ih =>
    obtain ⟨D, card, held⟩ := ih (Nat.lt_of_le_of_lt step.chainStep.fork_le before)
    cases step with
    | slot across =>
      refine ⟨D, card, fun i pos => ?_⟩
      rw [Internal.creditScan_snoc, Internal.stepCredit_slot_none] at pos
      split at pos
      · exact held i (by omega)
      · exact held i pos
    | block engine signed due ok =>
      obtain ⟨Ds, cardDs, heldDs⟩ :=
        step_block_deposit_keys_pre (Step.block engine signed due ok) before
      -- A key credited after one more step is credited before it or by the step.
      have union : ∀ i, 0 < Internal.creditScan (fun s => decide (s = .deposits)) (fun _ => false)
          i high (pre.snoc (Step.block engine signed due ok)) → i ∈ D ∪ Ds := fun i pos => by
        rw [Internal.creditScan_snoc] at pos
        split at pos
        · rcases Nat.eq_zero_or_pos (Internal.creditScan (fun s => decide (s = .deposits))
            (fun _ => false) i high pre) with zero | positive
          · exact Finset.mem_union_right _ (heldDs i (by omega))
          · exact Finset.mem_union_left _ (held i positive)
        · exact Finset.mem_union_left _ (held i pos)
      refine ⟨D ∪ Ds, ?_, union⟩
      show (D ∪ Ds).card ≤ preset.MAX_DEPOSITS.toNat * (pre.blockCount + 1)
      rw [Nat.mul_succ]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add card cardDs)

/-- Before Electra, no pending-deposit pass of a run credits a key.

Pending deposits come with Electra, and a block step reads no slot source. -/
theorem slotDeposit_zero_pre {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {x y : ForkedBeaconState preset} (shared : Run config checks g x)
    (tail : Run config checks x y) (before : y.fork < .pectra)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (i high : ℕ) :
    Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i high tail = 0 := by
  refine Internal.creditScan_eq_zero_of_steps _ _ i high tail fun {m n} step member => ?_
  obtain ⟨pre, post, -, -⟩ := DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
  have nBefore : n.fork < .pectra :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) before
  cases step with
  | block engine signed due ok =>
    show ((((Step.block (config := config) (checks := checks) engine signed due
      ok).balanceEvents.toOption.getD []).filter ((fun _ => false) ·.source)).map
        (Internal.keyCredit i)).sum = 0
    rw [List.filter_eq_nil_iff.mpr (fun a _ => by simp)]
    rfl
  | slot across =>
    have mBefore : m.fork < .pectra :=
      Nat.lt_of_le_of_lt (Step.slot across : Step config checks m n).chainStep.fork_le nBefore
    obtain ⟨events, eventsOk⟩ := (Step.slot across : Step config checks m n).balanceEvents_ok
      (Nat.lt_trans nBefore (by decide))
    have nPq : n.fork < .pq := Nat.lt_trans nBefore (by decide)
    have mPq : m.fork < .pq :=
      Nat.lt_of_le_of_lt (Step.slot across : Step config checks m n).chainStep.fork_le nPq
    obtain ⟨sites, -, -⟩ := DirectSafety.Apriori.Internal.Step.slot_deposit_site
      (shared.append pre) genesis across (.of_lt_pq nPq) (absurd · (Nat.not_le_of_lt mPq))
      (absurd · (Nat.not_le_of_lt mPq)) delay eventsOk
    show (((((Step.slot (config := config) (checks := checks)
      across).balanceEvents.toOption.getD []).filter
        ((fun s => decide (s = .deposits)) ·.source))).map (Internal.keyCredit i)).sum = 0
    simp only [eventsOk, Except.toOption, Option.getD_some]
    refine List.sum_eq_zero fun _ inMap => ?_
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp inMap
    obtain ⟨mem, test⟩ := List.mem_filter.mp inside
    obtain ⟨electra, -⟩ := sites e mem (by simpa using test)
    exact absurd (Nat.lt_of_le_of_lt electra mBefore) (Nat.lt_irrefl _)

/-- Before Electra, the cut block deposits of a run add to at most `MAX_DEPOSITS` caps a block.

A block credits at most `MAX_DEPOSITS` keys by deposits, and each key counts at most the cap. -/
theorem topUpC_sum_le_pre {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (before : y.fork < .pectra) (high : ℕ) (S : Finset ValidatorIndex) :
    ∑ v ∈ S, Internal.topUpC tail high v.toNat ≤
      preset.MAX_DEPOSITS.toNat * tail.blockCount * preset.MAX_EFFECTIVE_BALANCE.toNat := by
  classical
  obtain ⟨D, card, held⟩ := run_block_deposit_keys_pre tail before high
  -- Only the keys that the blocks credit count, each at most the cap.
  have only : ∑ v ∈ S with v.toNat ∈ D, Internal.topUpC tail high v.toNat =
      ∑ v ∈ S, Internal.topUpC tail high v.toNat :=
    Finset.sum_filter_of_ne fun v _ positive => held v.toNat
      (Nat.pos_of_ne_zero fun zero => positive (by
        rw [Internal.topUpC, Internal.topUpScan, zero, Nat.zero_min]))
  -- The keys of `S` that the blocks credit are at most those of `D`.
  have fit : (S.filter fun v => v.toNat ∈ D).card ≤ D.card :=
    Finset.card_le_card_of_injOn (fun v : ValidatorIndex => v.toNat)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)
  rw [← only]
  calc ∑ v ∈ S with v.toNat ∈ D, Internal.topUpC tail high v.toNat
      ≤ ∑ _v ∈ S.filter (fun v => v.toNat ∈ D), preset.MAX_EFFECTIVE_BALANCE.toNat :=
        Finset.sum_le_sum fun _ _ => min_le_right _ _
    _ = (S.filter fun v => v.toNat ∈ D).card * preset.MAX_EFFECTIVE_BALANCE.toNat := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ preset.MAX_DEPOSITS.toNat * tail.blockCount * preset.MAX_EFFECTIVE_BALANCE.toNat :=
        Nat.mul_le_mul_right _ (fit.trans card)

/-- Before Electra, the cut block deposits of a run fit one cap per deposit of each slot.

The slots are those of the epochs from the run's start through its end. -/
theorem topUpC_sum_le_window_pre {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (before : y.fork < .pectra) (high : ℕ) (S : Finset ValidatorIndex)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    ∑ v ∈ S, Internal.topUpC tail high v.toNat ≤
      ((getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch x.state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat *
          preset.MAX_EFFECTIVE_BALANCE.toNat := by
  refine (topUpC_sum_le_pre tail before high S).trans ?_
  have blocks := tail.blockCount_le_epochs positive
  calc preset.MAX_DEPOSITS.toNat * tail.blockCount * preset.MAX_EFFECTIVE_BALANCE.toNat
      ≤ preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch x.state).toNat) *
            preset.SLOTS_PER_EPOCH.toNat) * preset.MAX_EFFECTIVE_BALANCE.toNat :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ blocks)
    _ = _ := by ring

/-- The keys that one step credits by a pending-deposit pass. -/
private theorem step_deposit_keys {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- Two states.
    {x y : ForkedBeaconState preset}
    -- The state `x` is reached by a run from `g`.
    (shared : Run config checks g x)
    -- A step from `x` to `y`.
    (step : Step config checks x y) (beforePq : y.fork < .pq)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- A set `D` holds at most `MAX_PENDING_DEPOSITS_PER_EPOCH` keys per epoch that the step leaves.
    ∃ D : Finset ℕ, D.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) ∧
      -- Each key that the step credits by deposits at a slot, in a pending-deposit pass, is in `D`.
      ∀ i, 0 < Internal.stepCredit (fun _ => false) (fun s => decide (s = .deposits)) i step → i ∈ D
        := by
  classical
  cases step with
  | block engine signed due ok =>
    refine ⟨∅, by simp, fun i here => ?_⟩
    exfalso
    have zero : Internal.stepCredit (fun _ => false) (fun s => decide (s = .deposits)) i
        (Step.block engine signed due ok : Step config checks _ _) = 0 := by
      show ((((Step.block (config := config) (checks := checks) engine signed due
        ok).balanceEvents.toOption.getD []).filter ((fun _ => false) ·.source)).map
          (Internal.keyCredit i)).sum = 0
      rw [List.filter_eq_nil_iff.mpr (fun a _ => by simp)]
      rfl
    omega
  | slot across =>
    obtain ⟨events, eventsOk⟩ :=
      (Step.slot across : Step config checks x y).balanceEvents_ok_any_fork
    -- A slot step credits a key by deposits only if one of its deposit events does.
    have quiet : ∀ i, (∀ e ∈ events, e.source = .deposits → Internal.keyCredit i e = 0) →
        Internal.stepCredit (fun _ => false) (fun s => decide (s = .deposits)) i
          (Step.slot across : Step config checks x y) = 0 := fun i none' => by
      show (((((Step.slot (config := config) (checks := checks)
        across).balanceEvents.toOption.getD []).filter
          ((fun s => decide (s = .deposits)) ·.source))).map (Internal.keyCredit i)).sum = 0
      simp only [eventsOk, Except.toOption, Option.getD_some]
      exact List.sum_eq_zero fun _ member => by
        obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
        obtain ⟨mem, test⟩ := List.mem_filter.mp inside
        exact none' e mem (by simpa using test)
    by_cases any : ∃ e ∈ events, e.source = .deposits
    · obtain ⟨sites, ends, single⟩ :=
        DirectSafety.Apriori.Internal.Step.slot_deposit_site shared genesis across
          (.of_lt_pq beforePq)
          (absurd · (Nat.not_le_of_lt
            (Nat.lt_of_le_of_lt (Step.slot across : Step config checks x y).chainStep.fork_le
              beforePq)))
          (absurd · (Nat.not_le_of_lt
            (Nat.lt_of_le_of_lt (Step.slot across : Step config checks x y).chainStep.fork_le
              beforePq))) delay eventsOk
      have epochNext := ends any
      obtain ⟨e0, mem0, dep0⟩ := any
      obtain ⟨electra, a, b, matched, -, -, deposited, before0, after0⟩ := sites e0 mem0 dep0
      obtain ⟨-, -, rises⟩ := pending_deposit_rises a b matched electra deposited
      have oneEpoch : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat = 1 := by
        omega
      refine ⟨(Finset.range b.balances.data.size).filter fun i =>
          actualBalanceAt (⟨x.fork, a⟩ : ForkedBeaconState preset) i <
            actualBalanceAt (⟨x.fork, b⟩ : ForkedBeaconState preset) i, ?_, fun i here => ?_⟩
      · rw [oneEpoch, Nat.mul_one]
        exact rises
      · refine Finset.mem_filter.mpr ?_
        have mono : ∃ e ∈ events, e.source = .deposits ∧ 0 < Internal.keyCredit i e := by
          by_contra none
          have none' : ∀ e ∈ events, e.source = .deposits → Internal.keyCredit i e = 0 :=
            fun e mem dep => by
              by_contra ne
              exact none ⟨e, mem, dep, Nat.pos_of_ne_zero ne⟩
          have := quiet i none'
          omega
        obtain ⟨e, mem, dep, positive⟩ := mono
        -- A slot step records one deposit event, so it is the one that the site names.
        have same : e = e0 := list_eq_of_length_le_one single
          (List.mem_filter.mpr ⟨mem, by simpa using dep⟩)
          (List.mem_filter.mpr ⟨mem0, by simpa using dep0⟩)
        subst same
        unfold Internal.keyCredit at positive
        rw [before0, after0] at positive
        refine ⟨?_, ?_⟩
        · by_contra outside
          have outside' : ¬ i < b.balances.data.size := fun h =>
            outside (Finset.mem_range.mpr h)
          have missing : actualBalanceAt (⟨x.fork, b⟩ : ForkedBeaconState preset) i = 0 := by
            simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt outside')]
          omega
        · omega
    · refine ⟨∅, by simp, fun i here => ?_⟩
      exfalso
      have := quiet i fun e mem dep => absurd ⟨e, mem, dep⟩ any
      omega

/-- The keys that a run inside one sync period credits or debits fit three small sets. -/
theorem credited_piece {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {x y : ForkedBeaconState preset}
    -- A run `shared` leads from `g` to `x`, and the run `r` from `x` to `y`.
    (shared : Run config checks g x) (r : Run config checks x y)
    -- The run `r` starts at or after Altair.
    (altair : .altair ≤ x.fork) (beforePq : y.fork < .pq)
    -- The count of deposit keys reads a positive withdrawal delay.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The scans and the replay include only steps whose input epoch is at most `high + 1`.
    (high : ℕ)
    -- The states `x` and `y` are in the same sync committee period.
    (same : (getCurrentEpoch y.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      (getCurrentEpoch x.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) :
    -- Some set `B` has at most as many keys as the whole run `r` has blocks.
    ∃ B D : Finset ℕ, B.card ≤ r.blockCount ∧
      -- Some set `D` has at most `MAX_PENDING_DEPOSITS_PER_EPOCH` keys per elapsed epoch of `r`.
      D.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) ∧
      -- Take a key with positive block credits on `r` from rewards, slashings or sync.
      (∀ i, 0 < Internal.grossScan i high r →
      -- It is in `B`, or its public key at `y` is in the current sync committee of `x`.
      i ∈ B ∨ ∃ w, y.state.validators.data[i]? = some w ∧
        w.pubkey ∈ (x.state.currentSyncCommittee
          ⟨altair, r.fork_lt_pq_of_lt_pq beforePq⟩).value.pubkeys.toList) ∧
      -- Take a key with positive slot deposit credits on `r`, leaving out block deposits.
      (∀ i, 0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i high r) →
        -- It is in `D`.
        i ∈ D) ∧
      -- Take a successful replay `events` of `r`.
      (∀ events, r.balanceEvents high = .ok events → ∀ i, 0 < (events.map (Internal.syncDebit
        i)).sum →
        -- Its public key at `y` is in the current sync committee of `x`.
        ∃ w, y.state.validators.data[i]? = some w ∧
          w.pubkey ∈ (x.state.currentSyncCommittee
            ⟨altair, r.fork_lt_pq_of_lt_pq beforePq⟩).value.pubkeys.toList) ∧
      -- Each key `i` of `B` has a state `u` that a run reaches from `x`, and an index `p`.
      ∀ i ∈ B, ∃ (u : ForkedBeaconState preset) (_ : Run config checks x u) (p : ValidatorIndex),
        -- The proposer index at `u` is `p`, which is `i`.
        u.fork < .pq ∧ getBeaconProposerIndex u.state = .ok p ∧ p.toNat = i := by
  classical
  have altair : .altair ≤ x.fork ∧ x.fork < .pq := ⟨altair, r.fork_lt_pq_of_lt_pq beforePq⟩
  induction r with
  | nil =>
    refine ⟨∅, ∅, by simp, by simp, fun i pos => (Nat.lt_irrefl 0 pos).elim,
      fun i pos => (Nat.lt_irrefl 0 pos).elim, ?_, by simp⟩
    intro events replayed i pos
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at replayed
    subst replayed
    simp at pos
  | @snoc u l pre step ih =>
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have up := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have uEarly : u.fork < .pq := Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq
    have uSame : (getCurrentEpoch u.state).toNat /
        max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
          (getCurrentEpoch x.state).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := by
      have above := Nat.div_le_div_right
        (c := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) up
      have under := Nat.div_le_div_right
        (c := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) low
      omega
    obtain ⟨B, D, cardB, cardD, hB, hDep, hS, hP⟩ := ih uEarly uSame
    obtain ⟨Ds, cardDs, hDs⟩ := step_deposit_keys genesis (shared.append pre) step beforePq delay
    have cardUnion : (D ∪ Ds).card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch l.state).toNat - (getCurrentEpoch x.state).toNat) := by
      have joined := Nat.mul_le_mul_left preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
        (show (getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat +
          ((getCurrentEpoch l.state).toNat - (getCurrentEpoch u.state).toNat) ≤
            (getCurrentEpoch l.state).toNat - (getCurrentEpoch x.state).toNat by omega)
      rw [Nat.mul_add] at joined
      exact (Finset.card_union_le _ _).trans (Nat.le_trans (Nat.add_le_add cardD cardDs) joined)
    have depMem : ∀ i, 0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i
      high
        (pre.snoc step)) → i ∈ D ∪ Ds := by
      intro i pos
      rw [Internal.creditScan_snoc] at pos
      split at pos
      · by_cases prior : 0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits))
        i
            high pre)
        · exact Finset.mem_union_left _ (hDep i prior)
        · exact Finset.mem_union_right _ (hDs i (by omega))
      · exact Finset.mem_union_left _ (hDep i pos)
    have carry : ∀ (i : ℕ) (w : Validator), u.state.validators.data[i]? = some w →
        w.pubkey ∈ (x.state.currentSyncCommittee altair).value.pubkeys.toList →
          ∃ w', l.state.validators.data[i]? = some w' ∧
            w'.pubkey ∈ (x.state.currentSyncCommittee altair).value.pubkeys.toList := by
      intro i w found mem
      obtain ⟨w', found', same'⟩ :=
        key_persists (Run.nil.snoc step) (.inl beforePq) found
      exact ⟨w', found', same' ▸ mem⟩
    cases step with
    | slot ok =>
      refine ⟨B, D ∪ Ds, cardB, cardUnion, fun i pos => ?_, depMem, ?_, hP⟩
      have prior := grossScan_slot_pos i high pre ok pos
      rcases hB i prior with member | ⟨w, found, mem⟩
      · exact .inl member
      · exact .inr (carry i w found mem)
      intro events replayed i pos
      simp only [Run.balanceEvents, bind_ok_iff] at replayed
      obtain ⟨prior, priorOk, rest⟩ := replayed
      split at rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
        obtain ⟨added, addedOk, rfl⟩ := rest
        have zero := (Internal.slot_syncDebit_zero ok addedOk i).1
        simp only [List.map_append, List.sum_append, zero, Nat.add_zero] at pos
        obtain ⟨w, found, mem⟩ := hS prior priorOk i pos
        exact carry i w found mem
      · simp only [pure, Except.pure, Except.ok.injEq] at rest
        subst rest
        obtain ⟨w, found, mem⟩ := hS _ priorOk i pos
        exact carry i w found mem
    | @block f s t engine signed due ok =>
      have altair' : .altair ≤ f := Nat.le_trans altair.1 (fork_le_of_chainSteps pre.chainSteps)
      obtain ⟨K, cardK, hKp, hK⟩ := Internal.block_step_gross_keys (engine := engine) (signed :=
        signed)
        (due := due) (ok := ok) genesis apart (shared.append pre) altair'
      refine ⟨B ∪ K, D ∪ Ds, ?_, cardUnion, fun i pos => ?_, depMem, ?_, fun i hi => ?_⟩
      · exact (Finset.card_union_le _ _).trans (Nat.add_le_add cardB cardK)
      · rw [Internal.grossScan_snoc] at pos
        rcases Nat.eq_zero_or_pos (Internal.grossScan i high pre) with zero | prior
        · rcases hK i (by split at pos <;> omega) with member | ⟨altair', w, hv, mem⟩
          · exact .inl (Finset.mem_union_right _ member)
          · have committee := (Run.snoc pre (Step.block engine signed due ok)
                ).currentSyncCommittee_eq_of_same_period same altair'.1 altair.1 altair'.2
            exact .inr ⟨w, hv, by rw [← committee]; exact mem⟩
        · rcases hB i prior with member | ⟨w, found, mem⟩
          · exact .inl (Finset.mem_union_left _ member)
          · exact .inr (carry i w found mem)
      · intro events replayed i pos
        simp only [Run.balanceEvents, bind_ok_iff] at replayed
        obtain ⟨prior, priorOk, rest⟩ := replayed
        split at rest
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
          obtain ⟨added, addedOk, rfl⟩ := rest
          simp only [List.map_append, List.sum_append] at pos
          -- Take a key with positive sync debits in `events`.
          by_cases first : 0 < (prior.map (Internal.syncDebit i)).sum
          · obtain ⟨w, found, mem⟩ := hS prior priorOk i first
            exact carry i w found mem
          · have here : 0 < (added.map (Internal.syncDebit i)).sum := by omega
            obtain ⟨c, rest', aggregate, credit, debit, rfl, silent, -, synced⟩ :=
              Internal.blockStep_sync_split altair'
                uEarly addedOk
            simp only [List.map_append, List.sum_append, silent, Internal.syncDebit, ↓reduceIte,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add,
              Nat.add_zero] at here
            obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
            have matchedT : BalancesMatch run.result :=
              (frame_processBlock run.processedOk).balancesMatch
                (run_justified_separated (shared.append pre) genesis).1.balancesMatch
            have before : f < .pq := uEarly
            obtain ⟨w, hv, mem⟩ :=
              sync_debit_seat (i := i) ⟨altair', before⟩ synced matchedT (by omega)
            have committee := (Run.snoc pre (Step.block engine signed due ok)
                ).currentSyncCommittee_eq_of_same_period same altair' altair.1 before
            refine ⟨w, hv, ?_⟩
            rw [← committee]
            exact mem
        · simp only [pure, Except.pure, Except.ok.injEq] at rest
          subst rest
          obtain ⟨w, found, mem⟩ := hS _ priorOk i pos
          exact carry i w found mem
      · -- a proposer of an earlier block, or the proposer of this one
        rcases Finset.mem_union.mp hi with earlier | here
        · exact hP i earlier
        · obtain ⟨p, found, same⟩ := hKp i here
          exact ⟨⟨f, s⟩, pre, p, uEarly, found, same⟩

/-- The positions that hold a key of a committee of a list are at most the keys of the list.

The registry has distinct keys, and each committee has at most `SYNC_COMMITTEE_SIZE` keys. -/
private theorem listed_positions_card (state : BeaconState preset fork)
    (distinct : PubkeysDistinct state) (Ls : List (List Cryptography.Bls.BLSPubkey))
    (each : ∀ L ∈ Ls, L.length ≤ preset.SYNC_COMMITTEE_SIZE.toNat) :
    ((Finset.range state.validators.data.size).filter fun i =>
        ∃ w, state.validators.data[i]? = some w ∧ ∃ L ∈ Ls, w.pubkey ∈ L).card ≤
      preset.SYNC_COMMITTEE_SIZE.toNat * Ls.length := by
  classical
  have mapped : ((Finset.range state.validators.data.size).filter fun i =>
      ∃ w, state.validators.data[i]? = some w ∧ ∃ L ∈ Ls, w.pubkey ∈ L).card ≤
        Ls.flatten.toFinset.card := by
    refine Finset.card_le_card_of_injOn (keyAt state) (fun i member => ?_)
      (fun i mi j mj eq => ?_)
    · obtain ⟨w, found, L, hL, mem⟩ := (Finset.mem_filter.mp member).2
      simp only [keyAt, found, Option.map_some, Option.getD_some]
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨L, hL, mem⟩)
    · obtain ⟨w, found, -⟩ := (Finset.mem_filter.mp mi).2
      obtain ⟨w', found', -⟩ := (Finset.mem_filter.mp mj).2
      simp only [keyAt, found, found', Option.map_some, Option.getD_some] at eq
      exact distinct.index_eq found found' eq
  have total : Ls.flatten.length ≤ preset.SYNC_COMMITTEE_SIZE.toNat * Ls.length := by
    rw [List.length_flatten]
    have := List.sum_le_length_nsmul (Ls.map List.length) preset.SYNC_COMMITTEE_SIZE.toNat
      (fun a ha => by
        obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ha
        exact each L hL)
    simpa [List.length_map, smul_eq_mul, Nat.mul_comm] using this
  exact mapped.trans ((List.toFinset_card_le _).trans total)

/-- The positions that hold a key of a committee are at most the size of the committee.

It assumes that no two different keys of the run derive one legacy key.

Such a derivation at the upgrade to PQ would be a collision of SHAKE256 at 40 bytes. -/
private theorem seat_positions {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (r : Run config checks x y)
    (altair : .altair ≤ x.fork ∧ x.fork < .pq)
    (keys : ¬ LegacyKeyCollision (shared.append r).legacyKeys) :
    ∃ S : Finset ℕ, S.card ≤ preset.SYNC_COMMITTEE_SIZE.toNat ∧ ∀ (i : ℕ) (w : Validator),
      y.state.validators.data[i]? = some w →
        w.pubkey ∈ (x.state.currentSyncCommittee altair).value.pubkeys.toList → i ∈ S := by
  classical
  have distinct := (shared.append r).pubkeysDistinct_of_keys genesis keys
  let L := (x.state.currentSyncCommittee altair).value.pubkeys.toList
  refine ⟨(Finset.range y.state.validators.data.size).filter fun i =>
      ∃ w, y.state.validators.data[i]? = some w ∧ w.pubkey ∈ L, ?_, ?_⟩
  · have listed := listed_positions_card y.state distinct [L] (by simp [L])
    rw [List.length_singleton, Nat.mul_one] at listed
    refine le_trans (Finset.card_le_card ?_) listed
    intro i member
    obtain ⟨inside, w, found, mem⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨inside, w, found, L, List.mem_singleton_self L, mem⟩
  · intro i w found mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
      w, found, mem⟩

/-- The keys that a run credits or debits fit three sets, counted by the sync periods it touches. -/
theorem credited_pieces_seated {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {y : ForkedBeaconState preset} (beforePq : y.fork < .pq)
    -- The count of deposit keys reads a positive withdrawal delay.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The scans and the replay include only steps whose input epoch is at most `high + 1`.
    (high : ℕ) :
    -- Take a count `n` and a state `x` that a run reaches from `g`.
    ∀ (n : ℕ) {x : ForkedBeaconState preset}, Run config checks g x →
      -- Take a run `r` from `x` to `y` that starts at or after Altair.
      ∀ (r : Run config checks x y), .altair ≤ x.fork →
    -- The run `r` ends `n` sync committee periods after its start.
    (getCurrentEpoch y.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      (getCurrentEpoch x.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + n →
    -- Some lists `Ls` and sets `B`, `S`, `D` exist, and `B` has no more keys than `r` has blocks.
    ∃ (Ls : ℕ → List Cryptography.Bls.BLSPubkey) (B S D : Finset ℕ), B.card ≤ r.blockCount ∧
      -- The set `S` has at most `SYNC_COMMITTEE_SIZE` keys for each of the `n + 1` periods.
      S.card ≤ preset.SYNC_COMMITTEE_SIZE.toNat * (n + 1) ∧
      -- The set `D` has at most `MAX_PENDING_DEPOSITS_PER_EPOCH` keys per elapsed epoch of `r`.
      D.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) ∧
      (∀ i, 0 < Internal.grossScan i high r → i ∈ B ∨ i ∈ S) ∧
      -- Take a key with positive slot deposit credits on `r`, leaving out block deposits.
      (∀ i, 0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i high r) →
        -- It is in `D`, which covers the pending-deposit passes.
        i ∈ D) ∧
      -- Take a key with positive block credits on `r` from rewards, slashings or sync.
      (∀ i, 0 < Internal.grossScan i high r → i ∈ B ∨
        -- It holds a validator `w` at `y` for some period index `j`.
        ∃ w j, y.state.validators.data[i]? = some w ∧ j ≤ n ∧ w.pubkey ∈ Ls j) ∧
      -- Each key `i` of `B` has a state `u` that a run reaches from `x`, and an index `p`.
      (∀ i ∈ B, ∃ (u : ForkedBeaconState preset) (_ : Run config checks x u) (p : ValidatorIndex),
        -- The proposer index at `u` is `p`, which is `i`.
        u.fork < .pq ∧ getBeaconProposerIndex u.state = .ok p ∧ p.toNat = i) ∧
      -- Take a successful replay `events` of `r`.
      (∀ events, r.balanceEvents high = .ok events → ∀ i, 0 < (events.map (Internal.syncDebit
        i)).sum →
        i ∈ S ∧ ∃ w j, y.state.validators.data[i]? = some w ∧ j ≤ n ∧ w.pubkey ∈ Ls j) ∧
      -- For each period `j` up to `n`, the run `r` passes through a state `z` from Altair on.
      ∀ j ≤ n, ∃ (z : ForkedBeaconState preset) (r1 : Run config checks x z)
        (r2 : Run config checks z y) (alt : .altair ≤ z.fork ∧ z.fork < .pq), r1.append r2 = r ∧
        -- The state `z` is `j` sync committee periods after `x`.
        (getCurrentEpoch z.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
          (getCurrentEpoch x.state).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + j ∧
        -- The list `Ls j` is the public keys of the current sync committee at `z`.
        Ls j = (z.state.currentSyncCommittee alt).value.pubkeys.toList := by
  classical
  intro n
  induction n with
  | zero =>
    intro x shared r altair count
    have altair : .altair ≤ x.fork ∧ x.fork < .pq := ⟨altair, r.fork_lt_pq_of_lt_pq beforePq⟩
    obtain ⟨B, D, cardB, cardD, hB, hDep, hD, hP⟩ := Internal.credited_piece genesis apart shared r
      altair.1 beforePq delay high (by simpa using count)
    obtain ⟨S, cardS, hS⟩ := seat_positions genesis shared r altair
      ((shared.append r).not_legacyKeyCollision_of_lt_pq beforePq)
    refine ⟨fun _ => (x.state.currentSyncCommittee altair).value.pubkeys.toList, B, S, D, cardB,
      by simpa using cardS, cardD, fun i pos => ?_, hDep,
      fun i pos => (hB i pos).imp id fun ⟨w, found, mem⟩ => ⟨w, 0, found, Nat.le_refl _, mem⟩, hP,
      ?_, ?_⟩
    · rcases hB i pos with member | ⟨w, found, mem⟩
      · exact .inl member
      · exact .inr (hS i w found mem)
    · intro events replayed i pos
      obtain ⟨w, found, mem⟩ := hD events replayed i pos
      exact ⟨hS i w found mem, w, 0, found, Nat.le_refl _, mem⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact ⟨x, Run.nil, r, altair, Run.nil_append r, (Nat.add_zero _).symm, rfl⟩
  | succ n ih =>
    intro x shared r altair count
    have altair : .altair ≤ x.fork ∧ x.fork < .pq := ⟨altair, r.fork_lt_pq_of_lt_pq beforePq⟩
    obtain ⟨m, v, pre, step, post, split, hm, hv⟩ := Run.split_at_flip r
      (fun z => (getCurrentEpoch x.state).toNat /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat <
        (getCurrentEpoch z.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
      (Nat.lt_irrefl _) (by omega)
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have up := step.chainStep.epoch_le_succ
    have mSame : (getCurrentEpoch m.state).toNat /
        max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
          (getCurrentEpoch x.state).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := by
      have under := Nat.div_le_div_right
        (c := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) low
      omega
    have vNext : (getCurrentEpoch v.state).toNat /
        max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
          (getCurrentEpoch x.state).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 := by
      have above := Nat.div_le_div_right
        (c := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) up
      rw [Nat.succ_div] at above
      split at above <;> omega
    have mEarly : m.fork < .pq :=
      Nat.lt_of_le_of_lt (Nat.le_trans step.chainStep.fork_le
        (fork_le_of_chainSteps post.chainSteps)) beforePq
    have vAltair : .altair ≤ v.fork :=
      Nat.le_trans altair.1 (fork_le_of_chainSteps (pre.snoc step).chainSteps)
    obtain ⟨B₁, D₁, cardB₁, cardD₁, hB₁, hDep₁, hD₁, hP₁⟩ := Internal.credited_piece genesis apart
      shared pre
      altair.1 mEarly delay high (by simpa using mSame)
    obtain ⟨S₁, cardS₁, hS₁⟩ := seat_positions genesis shared pre altair
      ((shared.append pre).not_legacyKeyCollision_of_lt_pq mEarly)
    obtain ⟨Ls₂, B₂, S₂, D₂, cardB₂, cardS₂, cardD₂, hB₂, hDep₂, hG₂, hP₂, hD₂, hz₂⟩ := ih (x := v)
      (shared.append (pre.snoc step)) post vAltair
      (by omega)
    -- The step leaves an epoch, so it is a slot step: a block step keeps its epoch.
    have slotStep : ∃ ok, step = Step.slot ok := by
      cases step with
      | slot ok => exact ⟨ok, rfl⟩
      | @block f before after engine signed due ok =>
        exfalso
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        have same := processBlock_slot blockRun.processedOk
        have e : (getCurrentEpoch blockRun.result).toNat = (getCurrentEpoch before).toNat := by
          simp only [getCurrentEpoch, same]
        have hm' : ¬ (getCurrentEpoch x.state).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat <
              (getCurrentEpoch before).toNat /
                max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := hm
        have hv' : (getCurrentEpoch x.state).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat <
              (getCurrentEpoch blockRun.result).toNat /
                max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := hv
        rw [e] at hv'
        exact hm' hv'
    obtain ⟨ok, rfl⟩ := slotStep
    subst split
    obtain ⟨Ds, cardDs, hDs⟩ := step_deposit_keys genesis (shared.append pre) (Step.slot ok)
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq) delay
    have stepUp := UInt64.le_iff_toNat_le.mp
      (Step.slot ok : Step config checks m v).chainStep.currentEpoch_le
    have postUp := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    refine ⟨fun j => if j = 0 then (x.state.currentSyncCommittee altair).value.pubkeys.toList
        else Ls₂ (j - 1), B₁ ∪ B₂, S₁ ∪ S₂, D₁ ∪ Ds ∪ D₂, ?_, ?_, ?_, fun i pos => ?_,
      fun i pos => ?_, fun i pos => ?_, fun i hi => ?_, ?_, ?_⟩
    · rw [Run.blockCount_append]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add cardB₁ cardB₂)
    · refine (Finset.card_union_le _ _).trans ?_
      calc _ ≤ preset.SYNC_COMMITTEE_SIZE.toNat +
            preset.SYNC_COMMITTEE_SIZE.toNat * (n + 1) := Nat.add_le_add cardS₁ cardS₂
        _ = _ := by ring
    · have joined := Nat.mul_le_mul_left preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
        (show ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) +
          ((getCurrentEpoch v.state).toNat - (getCurrentEpoch m.state).toNat) +
            ((getCurrentEpoch y.state).toNat - (getCurrentEpoch v.state).toNat) ≤
              (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat by omega)
      rw [Nat.mul_add, Nat.mul_add] at joined
      exact (Finset.card_union_le _ _).trans (Nat.le_trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add cardD₁ cardDs)) cardD₂) joined)
    · rw [Internal.grossScan_append] at pos
      by_cases first : 0 < Internal.grossScan i high (pre.snoc (Step.slot ok))
      · have prior := grossScan_slot_pos i high pre ok first
        rcases hB₁ i prior with member | ⟨w, found, mem⟩
        · exact .inl (Finset.mem_union_left _ member)
        · exact .inr (Finset.mem_union_left _ (hS₁ i w found mem))
      · have later : 0 < Internal.grossScan i high post := by omega
        rcases hB₂ i later with member | member
        · exact .inl (Finset.mem_union_right _ member)
        · exact .inr (Finset.mem_union_right _ member)
    · rw [Internal.creditScan_append] at pos
      by_cases first : 0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i
        high
          (pre.snoc (Step.slot ok)))
      · rw [Internal.creditScan_snoc] at first
        split at first
        · by_cases prior : 0 < (Internal.creditScan (fun _ => false)
              (fun s => decide (s = .deposits)) i high pre)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hDep₁ i prior))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hDs i (by omega)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hDep₁ i first))
      · exact Finset.mem_union_right _ (hDep₂ i (by omega))
    · -- a credit in the first part is a proposer or a seat holder, and a seat persists
      rw [Internal.grossScan_append] at pos
      by_cases first : 0 < Internal.grossScan i high (pre.snoc (Step.slot ok))
      · have prior := grossScan_slot_pos i high pre ok first
        rcases hB₁ i prior with member | ⟨w, found, mem⟩
        · exact .inl (Finset.mem_union_left _ member)
        · have kept := (validatorKeys_prefix_and_distinct_of_chainSteps
            (Relation.ReflTransGen.head (Step.slot ok : Step config checks m v).chainStep
              post.chainSteps) (.inl beforePq)).1
          obtain ⟨w', found', same⟩ := validators_getElem?_of_validatorKeys_prefix kept found
          exact .inr ⟨w', 0, found', Nat.zero_le _, by simpa [same] using mem⟩
      · rcases hG₂ i (by omega) with member | ⟨w, j, found, hj, mem⟩
        · exact .inl (Finset.mem_union_right _ member)
        · exact .inr ⟨w, j + 1, found, by omega, by simpa using mem⟩
    · rcases Finset.mem_union.mp hi with first | later
      · exact hP₁ i first
      · obtain ⟨u, q, p, early', found, same⟩ := hP₂ i later
        exact ⟨u, (pre.snoc (Step.slot ok)).append q, p, early', found, same⟩
    · intro events replayed i pos
      obtain ⟨e1, ok1⟩ := (pre.snoc (Step.slot ok)).balanceEvents_ok_any_fork high
      obtain ⟨e2, ok2⟩ := post.balanceEvents_ok_any_fork high
      rw [DirectSafety.Apriori.Internal.balanceEvents_append _ _ high ok1 ok2] at replayed
      have joined := Except.ok.inj replayed
      subst joined
      simp only [List.map_append, List.sum_append] at pos
      -- Take a key with positive sync debits in `events`.
      by_cases first : 0 < ((e1.map (Internal.syncDebit i))).sum
      -- It is in `B`, or it holds a validator `w` at `y` for some period index `j`.
      · have seated : ∃ w, m.state.validators.data[i]? = some w ∧
            w.pubkey ∈ (x.state.currentSyncCommittee altair).value.pubkeys.toList := by
          simp only [Run.balanceEvents, bind_ok_iff] at ok1
          obtain ⟨prior, priorOk, rest⟩ := ok1
          split at rest
          · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
            obtain ⟨added, addedOk, rfl⟩ := rest
            have zero := (Internal.slot_syncDebit_zero ok addedOk i).1
            simp only [List.map_append, List.sum_append, zero, Nat.add_zero] at first
            exact hD₁ prior priorOk i first
          · simp only [pure, Except.pure, Except.ok.injEq] at rest
            subst rest
            exact hD₁ _ priorOk i first
        obtain ⟨w, found, mem⟩ := seated
        refine ⟨Finset.mem_union_left _ (hS₁ i w found mem), ?_⟩
        have kept := (validatorKeys_prefix_and_distinct_of_chainSteps
          (Relation.ReflTransGen.head (Step.slot ok : Step config checks m v).chainStep
            post.chainSteps) (.inl beforePq)).1
        obtain ⟨w', found', same⟩ := validators_getElem?_of_validatorKeys_prefix kept found
        exact ⟨w', 0, found', Nat.zero_le _, by simpa [same] using mem⟩
      · obtain ⟨inS, w, j, found, hj, mem⟩ := hD₂ e2 ok2 i (by omega)
        exact ⟨Finset.mem_union_right _ inS, w, j + 1, found, by omega, by simpa using mem⟩
    · intro j hj
      by_cases j0 : j = 0
      · subst j0
        exact ⟨x, Run.nil, (pre.snoc (Step.slot ok)).append post, altair, Run.nil_append _,
          (Nat.add_zero _).symm, by simp⟩
      · obtain ⟨z, r1, r2, alt, cut, per, hL⟩ := hz₂ (j - 1) (by omega)
        refine ⟨z, (pre.snoc (Step.slot ok)).append r1, r2, alt, ?_, ?_, ?_⟩
        · rw [← Run.append_assoc, cut]
        · omega
        · simpa [j0] using hL

/-- The keys that a run credits or debits fit three sets, counted by the sync periods it touches. -/
theorem credited_pieces {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {y : ForkedBeaconState preset} (beforePq : y.fork < .pq)
    -- The count of deposit keys reads a positive withdrawal delay.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The scans and the replay include only steps whose input epoch is at most `high + 1`.
    (high : ℕ) :
    -- Take a count `n` and a state `x` that a run reaches from `g`.
    ∀ (n : ℕ) {x : ForkedBeaconState preset}, Run config checks g x →
      -- Take a run `r` from `x` to `y` that starts at or after Altair.
      ∀ (r : Run config checks x y), .altair ≤ x.fork →
    -- The run `r` ends `n` sync committee periods after its start.
    (getCurrentEpoch y.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      (getCurrentEpoch x.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + n →
    -- Some sets `B`, `S` and `D` exist, and `B` has at most as many keys as `r` has blocks.
    ∃ B S D : Finset ℕ, B.card ≤ r.blockCount ∧
      -- The set `S` has at most `SYNC_COMMITTEE_SIZE` keys for each of the `n + 1` periods.
      S.card ≤ preset.SYNC_COMMITTEE_SIZE.toNat * (n + 1) ∧
      -- The set `D` has at most `MAX_PENDING_DEPOSITS_PER_EPOCH` keys per elapsed epoch of `r`.
      D.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) ∧
      -- Take a key with positive block credits on `r` from rewards, slashings or sync.
      (∀ i, 0 < Internal.grossScan i high r → i ∈ B ∨ i ∈ S) ∧
      -- Take a key with positive slot deposit credits on `r`, leaving out block deposits.
      (∀ i, 0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i high r) →
        -- It is in `D`, which covers the pending-deposit passes.
        i ∈ D) ∧
      -- Take a successful replay `events` of `r`.
      ∀ events, r.balanceEvents high = .ok events → ∀ i, 0 < (events.map (Internal.syncDebit i)).sum
        →
        -- It is in `S`.
        i ∈ S := by
  intro n x shared r altair count
  obtain ⟨_, B, S, D, cardB, cardS, cardD, hBS, hDep, -, -, hSD, _⟩ :=
    Internal.credited_pieces_seated genesis apart beforePq delay high n shared r altair count
  exact ⟨B, S, D, cardB, cardS, cardD, hBS, hDep,
    fun events replayed i pos => (hSD events replayed i pos).1⟩

/-- A key of an earlier registry has the same position in a later registry.

The later registry has distinct keys, and the earlier keys are a prefix of the later ones. -/
private theorem position_in_prefix {f f' : Fork} {x : BeaconState preset f}
    {t : BeaconState preset f'} (kept : validatorKeys x <+: validatorKeys t)
    (distinct : PubkeysDistinct t) {pk : Cryptography.Bls.BLSPubkey}
    (mem : pk ∈ validatorKeys x) {i : ℕ} {w : Validator}
    (found : t.validators.data[i]? = some w) (same : w.pubkey = pk) :
    ∃ v, x.validators.data[i]? = some v ∧ v.pubkey = pk := by
  simp only [validatorKeys] at mem
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  have foundX : x.validators.data[j]? = some v := by simpa using hj
  obtain ⟨cur, foundT, same'⟩ := validators_getElem?_of_validatorKeys_prefix kept foundX
  have index := distinct.index_eq found foundT (same.trans same'.symm)
  subst index
  exact ⟨v, foundX, rfl⟩

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The keys that a sync aggregate debits on both branches fit the committees of their periods. -/
theorem seat_union_card
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- C's run from the split to the counted state, and two epochs for the replays.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (high highC : ℕ)
    -- Three lists of events.
    {events eventsF eventsC : List (BalanceEvent preset)}
    -- The replay of the steps of R's run that start by epoch `high + 1` records `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The replay of the steps to the split that start by epoch `highC + 1` records `eventsF`.
    (replayedF : fromFin.balanceEvents highC = .ok eventsF)
    -- The replay of the steps of C's run that start by epoch `highC + 1` records `eventsC`.
    (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- Two sets of keys.
    (AV AK : Finset ℕ)
    -- Each key of `AV` has a positive sync debit on C's run from the finalized state.
    (debitsC : ∀ i ∈ AV, 0 < ((eventsF ++ eventsC).map (Internal.syncDebit i)).sum ∨
      -- Or it has positive gross credits there, and no state reached from `fin` names it proposer.
      (0 < Internal.grossScan i highC (fromFin.append tailC) ∧
        ∀ (u : ForkedBeaconState preset) (_ : Run config checks ⟨fork, fin⟩ u) (p : ValidatorIndex),
          u.fork < .pq → getBeaconProposerIndex u.state = .ok p → p.toNat ≠ i) ∨
      -- Or its validator at the split holds a seat of the split's current sync committee.
      ∃ w, split.validators.data[i]? = some w ∧
        w.pubkey ∈ (split.currentSyncCommittee
          ⟨h.altair, h.beforePq⟩).value.pubkeys.toList)
    -- Each key of `AK` has a positive sync debit on R's run, so it holds a seat there.
    (debitsR : ∀ i ∈ AK, 0 < (events.map (Internal.syncDebit i)).sum) :
    -- The two sets hold at most one sync committee of keys for each period counted below.
    (AV ∪ AK).card ≤ preset.SYNC_COMMITTEE_SIZE.toNat *
      -- Count the periods from the finalized state's through that of the epoch after the call.
      (((getCurrentEpoch pulled).toNat + 1) /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
        (getCurrentEpoch fin).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 +
      -- Add the depth, from `anc`'s finalized checkpoint to two past R's epoch, in whole periods.
      ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) /
        max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) := by
  -- The first two committees of R's run are the current and next ones at the split.
  --
  -- C's run holds them too.
  --
  -- So each key counts once, and the later committees of R's run count after C's.
  --
  -- The next committee at the start of a run is the current one at its end, if it crosses a period.
  classical
  have altairF : .altair ≤ fork ∧ fork < .pq := ⟨h.altair, h.beforePq⟩
  obtain ⟨toFin⟩ := h.toFin
  have apart := h.parameters.lookahead
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitPulled := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have pulledCounted := UInt64.le_iff_toNat_le.mp h.later
  have near := h.near
  have finalized := UInt64.le_iff_toNat_le.mp h.finalized
  simp only at finSplit
  generalize hP : max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = P at *
  -- the periods of the two runs
  have divFS := Nat.div_le_div_right (c := P) finSplit
  have divSP := Nat.div_le_div_right (c := P) splitPulled
  have divPC := Nat.div_le_div_right (c := P) pulledCounted
  have divCN := Nat.div_le_div_right (c := P) near
  have divSC : (getCurrentEpoch split).toNat / P ≤ (getCurrentEpoch counted).toNat / P :=
    Nat.div_le_div_right (Nat.le_trans splitPulled pulledCounted)
  have divRS : (getCurrentEpoch pulled).toNat / P - (getCurrentEpoch split).toNat / P ≤
      ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat) / P + 1 := by
    rcases Nat.le_total (getCurrentEpoch pulled).toNat (getCurrentEpoch split).toNat with
      order | order
    · have := Nat.div_le_div_right (c := P) order
      have nonneg :=
        Nat.zero_le (((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat) / P)
      omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le order
      rw [hd, Nat.add_sub_cancel_left]
      have := Nat.add_div_le_div_add_div_add_one (getCurrentEpoch split).toNat d P
      have nonneg := Nat.zero_le (d / P)
      omega
  have divDepth : ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat) / P ≤
      ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) / P :=
    Nat.div_le_div_right (by omega)
  have periodsR : (getCurrentEpoch pulled).toNat / P =
      (getCurrentEpoch split).toNat / P +
        ((getCurrentEpoch pulled).toNat / P - (getCurrentEpoch split).toNat / P) := by omega
  have periodsC : (getCurrentEpoch counted).toNat / P =
      (getCurrentEpoch fin).toNat / P +
        ((getCurrentEpoch counted).toNat / P - (getCurrentEpoch fin).toNat / P) := by omega
  obtain ⟨LsR, BR, SR, DR, -, -, -, -, -, -, -, debitR, familyR⟩ :=
    Internal.credited_pieces_seated h.genesis apart (y := ⟨fork, pulled⟩)
      (h.beforePq) (Internal.Setting.delay h) high
      ((getCurrentEpoch pulled).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
        (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
      (toFin.append fromFin) tail h.altair
      (by rw [hP]; exact periodsR)
  obtain ⟨LsC, BC, SC, DC, -, -, -, -, -, grossC, propC, debitC, familyC⟩ :=
    Internal.credited_pieces_seated h.genesis apart (y := ⟨fork, counted⟩)
      (h.beforePq) (Internal.Setting.delay h) highC
      ((getCurrentEpoch counted).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
        (getCurrentEpoch fin).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
      toFin (fromFin.append tailC) h.altair
      (by rw [hP]; exact periodsC)
  simp only [hP] at familyR familyC debitR debitC grossC
  have replayedRC : (fromFin.append tailC).balanceEvents highC = .ok (eventsF ++ eventsC) :=
    DirectSafety.Apriori.Internal.balanceEvents_append fromFin tailC highC replayedF replayedC
  have arith : ((getCurrentEpoch counted).toNat / P - (getCurrentEpoch fin).toNat / P + 1) +
      ((getCurrentEpoch pulled).toNat / P - (getCurrentEpoch split).toNat / P - 1) ≤
      ((getCurrentEpoch pulled).toNat + 1) / P - (getCurrentEpoch fin).toNat / P + 1 +
        ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) / P := by
    generalize (getCurrentEpoch counted).toNat / P = A at divCN ⊢
    generalize ((getCurrentEpoch pulled).toNat + 1) / P = B at divCN ⊢
    generalize (getCurrentEpoch fin).toNat / P = F
    generalize (getCurrentEpoch pulled).toNat / P = E at divRS ⊢
    generalize (getCurrentEpoch split).toNat / P = T at divRS ⊢
    generalize ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat) / P = D1
      at divRS divDepth
    generalize ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) / P = D2
      at divDepth ⊢
    omega
  generalize hnR : (getCurrentEpoch pulled).toNat / P - (getCurrentEpoch split).toNat / P = nR
    at *
  generalize hnC : (getCurrentEpoch counted).toNat / P - (getCurrentEpoch fin).toNat / P = nC
    at *
  -- the current and next committees at the split
  have keysSplit := (toFin.append fromFin).syncCommittee_keys h.genesis altairF
  generalize hLcur : (split.currentSyncCommittee altairF).value.pubkeys.toList = Lcur at *
  generalize hLnext : (split.nextSyncCommittee altairF).value.pubkeys.toList = Lnext at *
  have sizeOf : ∀ {f : Fork} (alt : .altair ≤ f ∧ f < .pq) (b : BeaconState preset f),
      (b.currentSyncCommittee alt).value.pubkeys.toList.length =
        preset.SYNC_COMMITTEE_SIZE.toNat := fun _ _ => Vector.length_toList
  -- R's first two committees are the current and next ones at the split
  have firstR : LsR 0 = Lcur := by
    obtain ⟨z, r1, -, alt, -, per, hL⟩ := familyR 0 (Nat.zero_le _)
    rw [hL, ← hLcur]
    exact r1.currentSyncCommittee_eq_of_same_period (by rw [hP]; simpa using per) alt.1
      altairF.1 alt.2
  have secondR : 1 ≤ nR → LsR 1 = Lnext := fun one => by
    obtain ⟨z, r1, -, alt, -, per, hL⟩ := familyR 1 one
    rw [hL, ← hLnext]
    exact r1.currentSyncCommittee_eq_nextSyncCommittee_of_next_period
      h.facts.syncPeriod (by rw [hP]; simpa using per) alt.1 altairF.1 alt.2
  -- C's committees hold them too
  have firstC : ∃ j ≤ nC, LsC j = Lcur := by
    refine ⟨(getCurrentEpoch split).toNat / P - (getCurrentEpoch fin).toNat / P, by omega, ?_⟩
    obtain ⟨z, r1, r2, alt, cut, per, hL⟩ := familyC
      ((getCurrentEpoch split).toNat / P - (getCurrentEpoch fin).toNat / P) (by omega)
    rw [hL, ← hLcur]
    rcases Run.prefix_total r1 r2 fromFin tailC cut rfl with ⟨r, -⟩ | ⟨r, -⟩
    · exact (r.currentSyncCommittee_eq_of_same_period
        (by rw [hP]; simp only; omega) altairF.1 alt.1 altairF.2).symm
    · exact r.currentSyncCommittee_eq_of_same_period
        (by rw [hP]; simp only; omega) alt.1 altairF.1 alt.2
  have secondC : 1 ≤ nR → ∃ j ≤ nC, LsC j = Lnext := fun one => by
    refine ⟨(getCurrentEpoch split).toNat / P - (getCurrentEpoch fin).toNat / P + 1,
      by omega, ?_⟩
    obtain ⟨z, r1, r2, alt, cut, per, hL⟩ := familyC
      ((getCurrentEpoch split).toNat / P - (getCurrentEpoch fin).toNat / P + 1) (by omega)
    rw [hL, ← hLnext]
    rcases Run.prefix_total r1 r2 fromFin tailC cut rfl with ⟨r, -⟩ | ⟨r, -⟩
    · exfalso
      have order := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r.chainSteps)
      simp only at order
      have := Nat.div_le_div_right (c := P) order
      omega
    · exact r.currentSyncCommittee_eq_nextSyncCommittee_of_next_period
        h.facts.syncPeriod (by rw [hP]; simp only; omega) alt.1 altairF.1 alt.2
  -- the positions that hold a key of the committees of each run
  have distinctR : PubkeysDistinct pulled :=
    ((toFin.append fromFin).append tail).pubkeysDistinct h.genesis (h.beforePq)
  have distinctC : PubkeysDistinct counted :=
    (toFin.append (fromFin.append tailC)).pubkeysDistinct h.genesis (h.beforePq)
  have eachC : ∀ L ∈ (List.range (nC + 1)).map LsC, L.length ≤ preset.SYNC_COMMITTEE_SIZE.toNat :=
    fun L member => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
      obtain ⟨z, r1, r2, alt, -, -, hL⟩ := familyC j (by
        have := List.mem_range.mp hj
        omega)
      rw [hL]
      exact (sizeOf alt z.state).le
  have eachR : ∀ L ∈ (List.range' 2 (nR - 1)).map LsR,
      L.length ≤ preset.SYNC_COMMITTEE_SIZE.toNat := fun L member => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
    obtain ⟨z, r1, r2, alt, -, -, hL⟩ := familyR j (by
      have := List.mem_range'_1.mp hj
      omega)
    rw [hL]
    exact (sizeOf alt z.state).le
  have cardC := listed_positions_card counted distinctC _ eachC
  have cardR := listed_positions_card pulled distinctR _ eachR
  rw [List.length_map, List.length_range] at cardC
  rw [List.length_map, List.length_range'] at cardR
  have keptR := (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps
    (.inl (h.beforePq))).1
  have keptC := (validatorKeys_prefix_and_distinct_of_chainSteps tailC.chainSteps
    (.inl (h.beforePq))).1
  have union_le := le_trans (Finset.card_union_le _ _) (Nat.add_le_add cardC cardR)
  refine le_trans (Finset.card_le_card ?_) (le_trans union_le ?_)
  · intro i member
    rcases Finset.mem_union.mp member with inV | inK
    · -- a key debited or credited on C's run holds a seat, unless it is a proposer
      obtain ⟨w, j, found, hj, mem⟩ : ∃ (w : Validator) (j : ℕ),
          counted.validators.data[i]? = some w ∧ j ≤ nC ∧ w.pubkey ∈ LsC j := by
        rcases debitsC i inV with spent | ⟨seen, notProposer⟩ | ⟨ws, foundS, memS⟩
        · obtain ⟨-, w, j, found, hj, mem⟩ := debitC (eventsF ++ eventsC) replayedRC i spent
          exact ⟨w, j, found, hj, mem⟩
        · rcases grossC i seen with proposed | ⟨w, j, found, hj, mem⟩
          · obtain ⟨u, q, p, uEarly, found, same⟩ := propC i proposed
            exact absurd same (notProposer u q p uEarly found)
          · exact ⟨w, j, found, hj, mem⟩
        · -- a seat of the split's current committee, which C's committees hold
          obtain ⟨jc, hjc, e⟩ := firstC
          obtain ⟨c, foundC, sameC⟩ := validators_getElem?_of_validatorKeys_prefix keptC foundS
          exact ⟨c, jc, foundC, hjc, by rw [sameC, e]; exact memS⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, w, found, LsC j,
          List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩, mem⟩)
    · obtain ⟨-, w, j, found, hj, mem⟩ := debitR events replayed i (debitsR i inK)
      by_cases late : 2 ≤ j
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, w, found, LsR j,
            List.mem_map.mpr ⟨j, List.mem_range'_1.mpr (by omega), rfl⟩, mem⟩)
      · -- a seat of the first two committees: the key is at its position in the split
        have inSplit : w.pubkey ∈ validatorKeys split ∧
            ∃ L ∈ (List.range (nC + 1)).map LsC, w.pubkey ∈ L := by
          rcases Nat.lt_or_ge j 1 with zero | one
          · have j0 : j = 0 := by omega
            subst j0
            rw [firstR] at mem
            obtain ⟨L, hL, hLmem⟩ : ∃ L ∈ (List.range (nC + 1)).map LsC, L = Lcur := by
              obtain ⟨jc, hjc, e⟩ := firstC
              exact ⟨LsC jc, List.mem_map.mpr ⟨jc, List.mem_range.mpr (by omega), rfl⟩, e⟩
            exact ⟨keysSplit.1 w.pubkey mem, L, hL,
              by rw [hLmem]; exact mem⟩
          · have j1 : j = 1 := by omega
            subst j1
            have oneR : 1 ≤ nR := hj
            rw [secondR oneR] at mem
            obtain ⟨L, hL, hLmem⟩ : ∃ L ∈ (List.range (nC + 1)).map LsC, L = Lnext := by
              obtain ⟨jc, hjc, e⟩ := secondC oneR
              exact ⟨LsC jc, List.mem_map.mpr ⟨jc, List.mem_range.mpr (by omega), rfl⟩, e⟩
            exact ⟨keysSplit.2 w.pubkey mem, L, hL,
              by rw [hLmem]; exact mem⟩
        obtain ⟨inKeys, L, hL, hLmem⟩ := inSplit
        obtain ⟨v, foundS, sameS⟩ := position_in_prefix keptR distinctR inKeys found rfl
        obtain ⟨c, foundC, sameC⟩ := validators_getElem?_of_validatorKeys_prefix keptC foundS
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp foundC).1, c, foundC, L, hL,
            by rw [sameC, sameS]; exact hLmem⟩)
  · rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ arith

/-- The keys that a run from the split credits or debits through a sync seat. -/
private theorem banded_keys_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run `tail` leads from the split to `x`, with a horizon `high`.
    {x : BeaconState preset fork} (tail : Run config checks ⟨fork, split⟩ ⟨fork, x⟩) (high : ℕ)
    -- The replay of `tail`, for the steps that start by epoch `high + 1`, gives `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- Each key of `keys` has a positive sum of four terms.
    (keys : Finset ℕ) (banded : ∀ i ∈ keys, 0 <
      -- One is its gross block credits from rewards, slashings and sync.
      Internal.grossScan i high tail +
      -- One is its deposit credits at epoch passes, which apply the deposits from Electra.
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i high tail) +
        -- One is its deposit credits in blocks, which apply the deposits before Electra.
        Internal.topUpScan tail high i +
        -- One is its sync debits in the replay `events`.
        (events.map (Internal.syncDebit i)).sum) :
    -- They are at most the run's proposers, its seat holders and its deposit recipients.
    keys.card ≤
      -- Each epoch that the run touches adds its slots and its deposit recipients.
      ((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1) *
          -- A block step has one proposer, and an epoch has at most one block for each slot.
          (preset.SLOTS_PER_EPOCH.toNat +
            -- The deposit recipients of an epoch are those of the pin, at the fork.
            (pinTerms config pulled anc fin).depositRecipients) +
        -- The seat holders are those of one sync committee for each period that the run touches.
        preset.SYNC_COMMITTEE_SIZE.toNat *
          ((getCurrentEpoch x).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
            (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat +
              1) := by
  classical
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  have apart := h.parameters.lookahead
  have shared : Run config checks g ⟨fork, split⟩ := toFin.append fromFin
  have slots := h.twoSlots
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
  have low : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch x).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have periodLe := Nat.div_le_div_right
    (c := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) low
  have periods : (getCurrentEpoch x).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat +
        ((getCurrentEpoch x).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
          (getCurrentEpoch split).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) := by omega
  obtain ⟨B, S, D, cardB, cardS, cardD, hBS, hD, hSD⟩ := Internal.credited_pieces h.genesis apart
    (y := ⟨fork, x⟩) (h.beforePq) (Internal.Setting.delay h) high
    ((getCurrentEpoch x).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
      (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    shared tail h.altair periods
  have cardD' : D.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      ((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat) := cardD
  -- The blocks of the run are at most one for each slot of its epochs.
  have blocks : tail.blockCount ≤
      ((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat := by
    have count : tail.blockCount ≤
        ((getCurrentEpoch x).toNat + 1 - (getCurrentEpoch split).toNat) *
          preset.SLOTS_PER_EPOCH.toNat := tail.blockCount_le_epochs positive
    have same : (getCurrentEpoch x).toNat + 1 - (getCurrentEpoch split).toNat =
        (getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1 := by omega
    rw [same] at count
    exact count
  -- The keys that a deposit credits are the deposit recipients of the run's epochs.
  obtain ⟨E, cardE, hE⟩ : ∃ E : Finset ℕ, E.card ≤
      ((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1) *
        (pinTerms config pulled anc fin).depositRecipients ∧
      ∀ i, 0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i high
        tail) + Internal.topUpScan tail high i → i ∈ E := by
    by_cases electra : .pectra ≤ fork
    · -- From Electra a block deposit credits nothing, and an epoch pass applies the deposits.
      refine ⟨D, ?_, fun i pos => hD i ?_⟩
      · rw [Internal.depositRecipients_of_electra config pulled anc fin electra]
        refine cardD'.trans ?_
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      · rw [Internal.topUpScan_of_electra tail electra] at pos
        omega
    · -- Before Electra no epoch pass applies a deposit, and a block applies `MAX_DEPOSITS`.
      have before : fork < .pectra := Nat.lt_of_not_le electra
      obtain ⟨T, cardT, hT⟩ := Internal.run_block_deposit_keys_pre tail before high
      refine ⟨T, ?_, fun i pos => hT i ?_⟩
      · rw [Internal.depositRecipients_eq]
        simp only [electra, ↓reduceIte]
        calc T.card ≤ preset.MAX_DEPOSITS.toNat * tail.blockCount := cardT
          _ ≤ preset.MAX_DEPOSITS.toNat *
              (((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1) *
                preset.SLOTS_PER_EPOCH.toNat) := Nat.mul_le_mul_left _ blocks
          _ = _ := by ring
      · have zero := Internal.slotDeposit_zero_pre h.genesis shared tail before
          (Internal.Setting.delay h) i high
        unfold Internal.topUpScan at pos
        omega
  have subset : keys ⊆ B ∪ S ∪ E := fun i member => by
    have pos := banded i member
    -- One is its gross block credits from rewards, slashings and sync.
    by_cases net : 0 < Internal.grossScan i high tail
    · rcases hBS i net with inB | inS
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ inB)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ inS)
    · by_cases dep : 0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i
          -- One is its deposit credits in blocks, which apply the deposits before Electra.
          high tail) + Internal.topUpScan tail high i
      · exact Finset.mem_union_right _ (hE i dep)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hSD events replayed i (by omega)))
  have total := (Finset.card_le_card subset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have expand : ((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1) *
      (preset.SLOTS_PER_EPOCH.toNat + (pinTerms config pulled anc fin).depositRecipients) =
        ((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1) *
          preset.SLOTS_PER_EPOCH.toNat +
        ((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1) *
          (pinTerms config pulled anc fin).depositRecipients := by ring
  omega

/-- The keys that a run from the split credits. -/
theorem credited_keys_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run from the split to a state `x`, and an epoch `high`.
    {x : BeaconState preset fork} (tail : Run config checks ⟨fork, split⟩ ⟨fork, x⟩) (high : ℕ) :
    -- Count the keys of `x` that the run's steps starting by epoch `high + 1` credit.
    ((Finset.range x.validators.data.size).filter fun i =>
        -- A key counts if blocks credit it by rewards, slashings or sync, or deposits credit it.
        0 < Internal.grossScan i high tail +
          (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i high tail) +
            Internal.topUpScan tail high i).card ≤
      -- They are at most its proposers and deposit recipients, epoch by epoch at the pin's fork.
      ((getCurrentEpoch x).toNat - (getCurrentEpoch split).toNat + 1) *
          (preset.SLOTS_PER_EPOCH.toNat + (pinTerms config pulled anc fin).depositRecipients) +
        -- Add its seat holders, one sync committee for each period that the run touches.
        preset.SYNC_COMMITTEE_SIZE.toNat *
          ((getCurrentEpoch x).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
            (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat +
              1) := by
  obtain ⟨events, replayed⟩ := tail.balanceEvents_ok_any_fork high
  exact banded_keys_le h tail high replayed _ fun i member => by
    have pos := (Finset.mem_filter.mp member).2
    omega

end Internal

/-! ## The classes of keys and their costs -/

section Costs

variable (pulled counted : BeaconState preset fork) (V : Finset ValidatorIndex)

namespace Internal

/-- The keys active at C. -/
def countedActiveVoters := activeVoters counted

/-- The keys active at R. -/
def pulledActiveVoters := activeVoters pulled

/-- The keys counted in C's quorum. -/
def countedQuorum := quorumVoters counted

/-- The keys that the costs sum over: counted at C, or active at C or R. -/
def costKeys := countedQuorum counted ∪ countedActiveVoters counted ∪ pulledActiveVoters pulled

/-- The balance of a key at C. -/
def countedBalance (v : ValidatorIndex) : ℕ :=
  balanceAt counted v.toNat

/-- The balance of a key at R. -/
def pulledBalance (v : ValidatorIndex) : ℕ :=
  balanceAt pulled v.toNat

/-- The balance at R that the scheduled-exit charge reads for a key whose exit R reads.

From Electra it is the key's balance at R.

Before Electra a block deposit can top the key up on another branch.

So it is the larger of its balance and its cap. -/
def exitingBalance (v : ValidatorIndex) : ℕ :=
  if .pectra ≤ fork then pulledBalance pulled v
  else max (pulledBalance pulled v) (PinTerms.capAt ⟨fork, pulled⟩ v.toNat)

/-- A key's balance at R is at most what the scheduled-exit charge reads for it. -/
theorem pulledBalance_le_exitingBalance (v : ValidatorIndex) :
    pulledBalance pulled v ≤ exitingBalance pulled v := by
  unfold exitingBalance
  split
  · exact le_rfl
  · exact le_max_left _ _

/-- The fall from R to C of the keys of `V` active at C. -/
def voterFallCost : ℤ := ∑ v ∈ costKeys pulled counted,
  if v ∈ V ∧ v ∈ countedActiveVoters counted then
    (pulledBalance pulled v : ℤ) - countedBalance counted v
  else 0

/-- The stake at R of the keys of `V` not active at C. -/
def inactiveVoterCost : ℤ := ∑ v ∈ costKeys pulled counted,
  if v ∈ V ∧ v ∉ countedActiveVoters counted then (pulledBalance pulled v : ℤ) else 0

/-- The rise from R to C of the keys outside `V` active at C and R and counted in C's quorum. -/
def stayingRiseCost : ℤ := ∑ v ∈ costKeys pulled counted,
  if v ∈ countedActiveVoters counted ∧ v ∈ pulledActiveVoters pulled ∧
      v ∈ countedQuorum counted ∧ v ∉ V then
    (countedBalance counted v : ℤ) - pulledBalance pulled v
  else 0

/-- The stake at C of the keys outside `V` counted in C's quorum but not active at C. -/
def previousOnlyCost : ℤ := ∑ v ∈ costKeys pulled counted,
  if v ∈ countedQuorum counted ∧ v ∉ countedActiveVoters counted ∧ v ∉ V then
    (countedBalance counted v : ℤ)
  else 0

/-- The stake at C of the keys active and counted at C but not active at R. -/
def joinedCost : ℤ := ∑ v ∈ costKeys pulled counted,
  if v ∈ countedActiveVoters counted ∧ v ∈ countedQuorum counted ∧
      v ∉ pulledActiveVoters pulled then
    (countedBalance counted v : ℤ)
  else 0

/-- The keys active at C and outside its quorum (slashed at C): minus twice their stake at C.

It also subtracts their stake at R if they are active there. -/
def outsideQuorumCost : ℤ := ∑ v ∈ costKeys pulled counted,
  if v ∈ countedActiveVoters counted ∧ v ∉ countedQuorum counted then
    -(2 * (countedBalance counted v : ℤ)) -
      (if v ∈ pulledActiveVoters pulled then (pulledBalance pulled v : ℤ) else 0)
  else 0

/-- Minus the stake at R of the keys outside `V` active at R, not at C and outside C's quorum. -/
def departedCost : ℤ := ∑ v ∈ costKeys pulled counted,
  if v ∈ pulledActiveVoters pulled ∧ v ∉ countedActiveVoters counted ∧
      v ∉ countedQuorum counted ∧ v ∉ V then
    -(pulledBalance pulled v : ℤ)
  else 0

/-- The keys of `V` not active at C. -/
def countedInactiveVoters : Finset ValidatorIndex := V.filter (· ∉ countedActiveVoters counted)

/-- The staying keys: outside `V`, active at C and R, and counted in C's quorum. -/
def stayingKeys : Finset ValidatorIndex :=
  (countedActiveVoters counted).filter fun v =>
    v ∈ pulledActiveVoters pulled ∧ v ∈ countedQuorum counted ∧ v ∉ V

/-- The previous-only keys: outside `V`, counted in C's quorum but not active at C. -/
def previousOnlyKeys : Finset ValidatorIndex :=
  (countedQuorum counted).filter fun v => v ∉ countedActiveVoters counted ∧ v ∉ V

/-- The joined keys: active and counted at C but not active at R. -/
def joinedKeys : Finset ValidatorIndex :=
  (countedActiveVoters counted).filter fun v =>
    v ∈ countedQuorum counted ∧ v ∉ pulledActiveVoters pulled

/-- The newly slashed keys: in R's registry, unslashed at the split and slashed at C. -/
def newlySlashed (split : BeaconState preset fork) : Finset ValidatorIndex :=
  ((Finset.range pulled.validators.data.size).image UInt64.ofNat).filter fun v =>
    slashedFlagAt counted v.toNat = some true ∧ slashedFlagAt split v.toNat = some false

/-- The created slashed keys: beyond the split's registry and slashed at C. -/
def createdSlashed (split : BeaconState preset fork) : Finset ValidatorIndex :=
  ((Finset.range counted.validators.data.size).image UInt64.ofNat).filter fun v =>
    split.validators.data.size ≤ v.toNat ∧ slashedFlagAt counted v.toNat = some true

end Internal

end Costs

namespace Internal

/-! ## Sums over validator indices, read at positions -/

/-- A position that holds a validator and meets a test is among the positions that meet it. -/
theorem mem_positions_filter (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) {i : ℕ} {w : Validator}
    (found : state.validators.data[i]? = some w) {p : ℕ → Prop} [DecidablePred p] (test : p i) :
    i ∈ (pinTerms config state ancestor finalizedState).positions.filter p :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, test⟩

/-- A flag read from the validator at a position can hold only where the position holds one.

The flag is the `any` of the validator, or its `map` read with a default of `false`. -/
theorem validator_of_flag {state : BeaconState preset fork} {i : ℕ} {f : Validator → Bool}
    (flag : (state.validators.data[i]?).any f = true ∨
      ((state.validators.data[i]?).map f).getD false = true) :
    ∃ w, state.validators.data[i]? = some w := by
  cases found : state.validators.data[i]? with
  | none =>
    rw [found] at flag
    simp at flag
  | some w => exact ⟨w, rfl⟩

/-- A voter active at the epoch of a state holds a validator there that is active at that epoch. -/
theorem active_of_activeVoters {s : BeaconState preset fork} (indexable : s.RegistryIndexable)
    {v : ValidatorIndex} (member : v ∈ activeVoters s) :
    ∃ w, s.validators.data[v.toNat]? = some w ∧
      isActiveValidator w (getCurrentEpoch s) = true := by
  have listed : v ∈ getActiveValidatorIndices s (getCurrentEpoch s) := by
    simpa [activeVoters] using member
  exact (mem_getActiveValidatorIndices_of_indexable indexable).mp listed

end Internal

end PinDrift
end EthLib.Consensus.Models.Network
