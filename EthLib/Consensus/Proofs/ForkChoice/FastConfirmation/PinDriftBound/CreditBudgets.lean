module

import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.LookaheadActive
import Mathlib.Data.Nat.ModEq
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
import Mathlib.Algebra.Order.Floor.Div
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.BalanceBounds
public import EthLib.Consensus.Proofs.Accessors.DrawBounds

@[expose] public section

namespace EthLib.Consensus.Models.Network
namespace PinDrift

open Base Uint64 Models DirectSafety
open DirectSafety.Apriori.Internal (recordBalance_single)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

section Terms
variable {g : ForkedBeaconState preset} {split fin pulled anc counted : BeaconState preset fork}
  {V : Finset ValidatorIndex}

namespace Internal

/-- The low bound of an existing key is covered by its exit charge and its sync debits. -/
private theorem existing_low_le_charge
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    {events : List (BalanceEvent preset)}
    -- The events of the run from the finalized state to C, by R's epoch plus one, are `events`.
    (replayed : (fromFin.append tailC).balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    (v : ValidatorIndex)
    -- Each charge of the key on C's run assigns an exit epoch at most C's epoch.
    (epochLe : ∀ c ∈ tailC.departureCharges, c.index = v.toNat →
      c.epoch ≤ (getCurrentEpoch counted).toNat) (val : Validator)
    -- The finalized state holds `val` at position `v`.
    (initial : fin.validators.data[v.toNat]? = some val)
    -- C's run has a departure charge of the key.
    (charged : ∃ c ∈ tailC.departureCharges, c.index = v.toNat) :
    -- The pin's low bound of the key is at most the sum below.
    (pinTerms config pulled anc fin).lowEB v.toNat ≤
      -- That is its exit charge, its effective balance at the exit call, plus its sync debits.
      Internal.exitQ tailC v.toNat + (events.map (Internal.syncDebit v.toNat)).sum := by
  -- The bound reads the floor of its balance from the finalized state.
  --
  -- The lower bound accounts separately for penalties and due partial withdrawals.
  --
  -- The hysteresis is covered by the activation balance.
  have bound := Internal.existing_low_explicit h electra fromFin tailC replayed v epochLe val
      initial
    charged
  have drop : (pinTerms config pulled anc fin).drop v.toNat =
      ((pinTerms config pulled anc fin).leakAt
          (balanceAt fin v.toNat -
            actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) v.toNat +
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) v.toNat + 1) +
        ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
          ((pinTerms config pulled anc fin).leakAt
            (min (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) v.toNat)
              (maxEffectiveBalanceAtFork preset fork val).toNat +
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) v.toNat + 1) +
        preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rw [Internal.drop_of_found config pulled anc fin initial, Internal.base0_of_found config pulled
      anc fin initial]
    rfl
  rw [Internal.lowEB_unfold, drop]
  exact bound

/-- The new-key floor equals the minimum departure charge plus the sync-debit allowance. -/
private theorem exitFloor_add_slack (h : Setting config checks g split fin pulled anc counted V) :
    (pinTerms config pulled anc fin).exitFloor + (pinTerms config pulled anc fin).newKeySlack =
      (pinTerms config pulled anc fin).newKeyFloor := by
  have newKey := h.facts.newKey fork
  have size := h.facts.incrementSize
  have floorEq : (pinTerms config pulled anc fin).newKeyFloor =
      2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat := rfl
  have exitEq : (pinTerms config pulled anc fin).exitFloor =
      max 1 (min (config.EJECTION_BALANCE.toNat - preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        (pinTerms config pulled anc fin).newKeyFloor) := rfl
  have slack : (pinTerms config pulled anc fin).newKeySlack =
      (pinTerms config pulled anc fin).newKeyFloor -
        (pinTerms config pulled anc fin).exitFloor := rfl
  omega

/-- A key that is not yet activated at the finalized state and has a small charge loses seats. -/
private theorem pending_key_claim
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    {events : List (BalanceEvent preset)}
    -- The events of the run from the finalized state to C, by R's epoch plus one, are `events`.
    (replayed : (fromFin.append tailC).balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    (v : ValidatorIndex)
    -- Each charge of the key on C's run assigns an exit epoch at most C's epoch.
    (epochLe : ∀ c ∈ tailC.departureCharges, c.index = v.toNat →
      c.epoch ≤ (getCurrentEpoch counted).toNat)
    -- C's run has a departure charge of the key.
    (charged : ∃ c ∈ tailC.departureCharges, c.index = v.toNat)
    -- The exit charge of the key is less than the pin's minimum departure charge.
    (small : Internal.exitQ tailC v.toNat < (pinTerms config pulled anc fin).exitFloor)
    -- The key is missing at the finalized state, or its activation there is unassigned.
    (fresh : fin.validators.data[v.toNat]? = none ∨
      ∃ w, fin.validators.data[v.toNat]? = some w ∧ w.activationEpoch = FAR_FUTURE_EPOCH) :
    -- The sync debits of the key over `events` exceed the sync-debit allowance of a new key.
    (pinTerms config pulled anc fin).newKeySlack < (events.map (Internal.syncDebit v.toNat)).sum :=
      by
  -- The key activates on the run from the finalized state.
  --
  -- So it keeps at least the new-key balance floor less its sync debits.
  --
  -- It has no partial withdrawals queued, since a request needs an active key.
  --
  -- Before Electra no step pays a partial withdrawal from a queue.
  --
  -- The charge splits C's run at the step that exits the key.
  --
  -- The key is activated there, by `charge_activated`.
  --
  -- The key is active at that state, so the floor of a new key reads its effective balance.
  --
  -- That balance is the charge, and the floor adds the key's sync debits and partial payments.
  --
  -- The partial payments are none, since no queued entry names the key at the finalized state.
  --
  -- An entry queued later is not due in the window.
  classical
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨c, cMember, cIndex⟩ := charged
  obtain ⟨a, b, pre, step, post, split', vv, w, found, foundB, unset, set, activated, amount,
    epoch⟩ := Internal.charge_activated (x := ⟨fork, split⟩) h.altair tailC
      (.inl (h.beforePq)) c
    (tailC.departure_charge_site c cMember)
  rw [cIndex] at found foundB
  -- the charge counts, so `exitQ` is its amount
  have exitQEq : Internal.exitQ tailC v.toNat = c.amount := by
    rcases Internal.exitQ_cases tailC v.toNat with ⟨none, -⟩ | ⟨d, dMember, dIndex, -, dQ⟩
    · exact absurd (epochLe c cMember cIndex) (none c cMember cIndex)
    · rw [Internal.charge_unique tailC dMember cMember (dIndex.trans cIndex.symm)] at dQ
      by_cases electra : .pectra ≤ fork
      · exact dQ.trans (Internal.chargePrice_of_electra electra c)
      -- before Electra a due charge costs the cap, which is not small
      rw [dQ, Internal.chargePrice_of_pre electra] at small
      exact absurd small (Nat.not_lt.mpr (Internal.exitFloor_le_cap h))
  -- the run from the finalized state to the exit step, and its events, a prefix of the replay
  have shape : fromFin.append ((pre.snoc step).append post) =
      (fromFin.append pre).append ((Run.nil.snoc step).append post) := by
    rw [pre.snoc_append_eq, Run.append_assoc]
  rw [← split', shape] at replayed
  obtain ⟨prior, priorOk, isPrefix⟩ := Run.balanceEvents_prefix (fromFin.append pre)
    ((Run.nil.snoc step).append post) (getCurrentEpoch pulled).toNat events replayed
  have aEpoch : (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch counted).toNat :=
    UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)
  have aInside : (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
    have := h.near
    omega
  -- The run stays in the fork of the finalized state.
  have aFork : a.fork ≤ fork := fork_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps
  have finite : (getCurrentEpoch a.state).toNat < FAR_FUTURE_EPOCH.toNat := by
    have ne := getCurrentEpoch_ne_farFuture h.twoSlots a.state
    have := (getCurrentEpoch a.state).toNat_lt
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have : (getCurrentEpoch a.state).toNat ≠ FAR_FUTURE_EPOCH.toNat := fun eq =>
      ne (UInt64.toNat_inj.mp eq)
    omega
  have active : isActiveAt a.state (getCurrentEpoch a.state) v.toNat = true := by
    refine isActiveAt_eq_true_iff.mpr ⟨vv, found, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨activated, by rw [unset]; exact UInt64.lt_iff_toNat_lt.mpr finite⟩
  have pending : ∀ u, fin.validators.data[v.toNat]? = some u →
      (getCurrentEpoch (⟨fork, fin⟩ : ForkedBeaconState preset).state).toNat + 1 <
        u.activationEpoch.toNat := by
    intro u foundFin
    rcases fresh with none | ⟨u', foundFin', far⟩
    · rw [none] at foundFin
      cases foundFin
    · obtain rfl := Option.some.inj (foundFin.symm.trans foundFin')
      rw [far]
      exact getCurrentEpoch_succ_lt_farFuture h.twoSlots fin
  have floor := Internal.Run.new_key_effective_floor toFin h.genesis h.parameters h.caps h.aligned
    h.twoSlots (getCurrentEpoch pulled).toNat h.guard (fromFin.append pre)
    (fun before => Nat.lt_of_le_of_lt aFork before)
    (fun toM mFork inside =>
      Internal.Setting.small h toM (fun _ => Nat.le_trans mFork aFork) inside)
    (.inr ⟨h.altair, aFork⟩) (Nat.lt_of_le_of_lt aFork (h.beforePq)) aInside
    h.window (Internal.Setting.delay h) h.bands h.facts v.toNat
    pending active priorOk
  have toUInt : v.toNat.toUInt64 = v := by simp
  have partials : (prior.map (DirectSafety.Apriori.Internal.floorPartialDebit
      v.toNat.toUInt64)).sum = 0 := by
    rw [toUInt]
    by_cases electra : .pectra ≤ fork
    swap
    -- Before Electra every event of the run starts before Electra, so it pays no partial.
    · refine List.sum_eq_zero fun n member => ?_
      obtain ⟨e, eMember, rfl⟩ := List.mem_map.mp member
      have order := DirectSafety.replay_event_fork_le_any_fork toFin (fromFin.append pre)
        h.genesis (.inl (Nat.lt_of_le_of_lt aFork (h.beforePq)))
        (getCurrentEpoch pulled).toNat aInside
        prior
        priorOk e eMember
      have before : ¬ .pectra ≤ e.before.fork := fun later =>
        electra (Nat.le_trans later (Nat.le_trans order aFork))
      simp [DirectSafety.Apriori.Internal.floorPartialDebit, before]
    -- no queued partial withdrawal names the key at the finalized state, which has no activation
    have genesisPartials : Internal.AssignedPartials g.state := by
      have before := h.genesis.before
      intro fork
      exact (Nat.not_le_of_lt before (Nat.le_trans (by decide) fork)).elim
    have finPartials : Internal.AssignedPartials fin :=
      (Internal.CapStep.run toFin h.caps).2.1 genesisPartials
    have noEntry : ((((fin.pendingPartialWithdrawals electra).data.toList.filter
        fun entry => decide (entry.validatorIndex = v)).filter
          (fun entry => entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1)).map
            (·.amount.toNat)).sum = 0 := by
      have none : (fin.pendingPartialWithdrawals electra).data.toList.filter
          (fun entry => decide (entry.validatorIndex = v)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro entry member same
        obtain ⟨u, foundU, assignedU⟩ := finPartials electra entry member
        rw [of_decide_eq_true same] at foundU
        rcases fresh with absent | ⟨u', foundU', far⟩
        · rw [absent] at foundU
          cases foundU
        · obtain rfl := Option.some.inj (foundU.symm.trans foundU')
          exact assignedU far
      rw [none]
      rfl
    have debits := Internal.Run.partialDebit_le (fromFin.append pre) electra
      (h.indexable_of_fin (fromFin.append pre))
      (.of_lt_pq (Nat.lt_of_le_of_lt aFork (h.beforePq)))
      (getCurrentEpoch pulled).toNat ((getCurrentEpoch pulled).toNat + 1) aInside
      (Internal.window_short h) v priorOk
    exact Nat.le_zero.mp (noEntry ▸ debits)
  have order := exitFloor_add_slack h
  have floorEq : (pinTerms config pulled anc fin).newKeyFloor =
      2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat := rfl
  dsimp only at floor
  have effective : effectiveAt a v.toNat = c.amount := by
    simp only [effectiveAt, found, Option.map_some, Option.getD_some]
    exact amount.symm
  have prefixSum : (prior.map (Internal.syncDebit v.toNat)).sum ≤ (events.map (Internal.syncDebit
    v.toNat)).sum := by
    obtain ⟨rest, rfl⟩ := isPrefix
    simp only [List.map_append, List.sum_append]
    omega
  omega

/-- A previous-only key not exiting at the call, with a small charge, is low or loses seats. -/
private theorem small_charge_claim
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    {events : List (BalanceEvent preset)}
    -- The events of the run from the finalized state to C, by R's epoch plus one, are `events`.
    (replayed : (fromFin.append tailC).balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    (v : ValidatorIndex)
    -- At C, the key's activation epoch is at most R's epoch.
    (activatedBy : ∀ c, counted.validators.data[v.toNat]? = some c →
      c.activationEpoch.toNat ≤ (getCurrentEpoch pulled).toNat)
    -- Each charge of the key on C's run assigns an exit epoch at most C's epoch.
    (epochLe : ∀ c ∈ tailC.departureCharges, c.index = v.toNat →
      c.epoch ≤ (getCurrentEpoch counted).toNat)
    -- C's run has a departure charge of the key.
    (charged : ∃ c ∈ tailC.departureCharges, c.index = v.toNat)
    -- A small charge is below the minimum used to count departures.
    (small : Internal.exitQ tailC v.toNat < (pinTerms config pulled anc fin).exitFloor) :
    -- The key is then a low key, or its sync debits from finality exceed the new-key allowance.
    (pinTerms config pulled anc fin).lowB v.toNat = true ∨
      (pinTerms config pulled anc fin).newKeySlack < (events.map (Internal.syncDebit v.toNat)).sum
        := by
  -- A key that is not activated at the finalized state can lose committee seats.
  --
  -- For an activated key, R reads the assigned activation and an epoch before withdrawal.
  --
  -- Its departure charge and debits cover the lower bound.
  classical
  by_cases fresh : fin.validators.data[v.toNat]? = none ∨
      ∃ w, fin.validators.data[v.toNat]? = some w ∧ w.activationEpoch = FAR_FUTURE_EPOCH
  · exact .inr (pending_key_claim h fromFin tailC replayed v epochLe charged small fresh)
  obtain ⟨absent, notFar⟩ := not_or.mp fresh
  obtain ⟨w, found⟩ := Option.ne_none_iff_exists'.mp absent
  have activated : w.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far => notFar ⟨w, found, far⟩
  by_cases rich : (pinTerms config pulled anc fin).newKeySlack <
      (events.map (Internal.syncDebit v.toNat)).sum
  · exact .inr rich
  refine .inl (Internal.lowB_intro config pulled anc fin
    (Internal.activated_key_at_pulled h tailC v activatedBy charged found activated) ?_)
  have floor := existing_low_le_charge h electra fromFin tailC replayed v epochLe w found charged
  have order := exitFloor_add_slack h
  omega

/-- The total active balance at each step of a run from the finalized state is bounded.

It is at most three halves of the pulled total.

The run ends at most one epoch after the pulled epoch.

The guard bounds the active balance at each step. -/
theorem step_band_of_guard (h : Setting config checks g split fin pulled anc counted V)
    {e : BeaconState preset fork} (r : Run config checks ⟨fork, fin⟩ ⟨fork, e⟩)
    (within : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {pulledTotal : Gwei} (pulledOk : getTotalActiveBalance pulled = .ok pulledTotal) :
    ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      r.Contains step → ∀ T : Gwei, getTotalActiveBalance w.state = .ok T →
        2 * T.toNat ≤ 3 * pulledTotal.toNat := by
  intro u w step member T read
  obtain ⟨pre, post, _, _⟩ :=
    DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
  have wEpoch : (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch e).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
  exact (total_band_of_setting h (pre.snoc step) (fun _ => fork_le_of_chainSteps post.chainSteps)
    (by omega) read pulledOk).2

/-- The sync debits of any keys over a run from the finalized block fit the window's envelope. -/
theorem syncDebits_window_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run goes from the finalized state to a state `e`.
    {e : BeaconState preset fork} (run : Run config checks ⟨fork, fin⟩ ⟨fork, e⟩)
    -- The run ends at an epoch of at most one past R's.
    (within : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- The balance events that the run records.
    {events : List (BalanceEvent preset)}
    -- The run records `events` for its steps that start by the epoch after R's.
    (replayed : run.balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- Any set `S` of keys.
    (S : Finset ValidatorIndex) :
    -- The sync debits of `S` are at most one envelope at R's total per seat and slot.
    ∑ v ∈ S, (events.map (Internal.syncDebit v.toNat)).sum ≤
      -- The slots are those of the epochs from the finalized one through the run's end.
      ((getCurrentEpoch e).toNat + 1 - (getCurrentEpoch fin).toNat) *
        preset.SLOTS_PER_EPOCH.toNat * preset.SYNC_COMMITTEE_SIZE.toNat *
          PinTerms.syncEnvelope preset
            ((getTotalActiveBalance pulled).toOption.getD 0).toNat := by
  obtain ⟨pulledTotal, pulledOk⟩ := h.pulledTotal
  have band : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ T : Gwei, getTotalActiveBalance w.state = .ok T →
        2 * T.toNat ≤ 3 * pulledTotal.toNat :=
    Internal.step_band_of_guard h run within pulledOk
  have debits := (Internal.Run.syncDebits_le run h.altair (h.beforePq)
    (getCurrentEpoch pulled).toNat
    replayed pulledTotal.toNat (fun step member _ => band step member)
    (S.image fun v : ValidatorIndex => v.toNat)).1
  rw [Finset.sum_image fun _ _ _ _ same => UInt64.toNat_inj.mp same] at debits
  rwa [pulledOk]

/-- The seat count bounds how many keys can exceed the new-key sync-debit allowance. -/
private theorem card_seat_keys_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The balance events of the shared segment and C's run.
    {events : List (BalanceEvent preset)}
    -- The two runs record `events` for their steps that start by the epoch after R's.
    (replayed : (fromFin.append tailC).balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- A set `B` of keys.
    (B : Finset ValidatorIndex)
    -- Each key of `B` has more sync debits than the new-key allowance.
    (seats : ∀ v ∈ B, (pinTerms config pulled anc fin).newKeySlack <
      (events.map (Internal.syncDebit v.toNat)).sum) :
    -- The number of keys of `B` is at most the number of new-key seats.
    B.card ≤ (pinTerms config pulled anc fin).newKeySeats := by
  -- Take the sync debits of any keys over the run from the finalized state to C's state.
  --
  -- They fit one envelope.
  --
  -- The envelope is for each seat and slot of the window.
  --
  -- A key over the slack has at least one more than the slack.
  --
  -- So the keys number at most the debits over the slack.
  classical
  have debits := Internal.syncDebits_window_le h (fromFin.append tailC) h.near replayed B
  have each : B.card * ((pinTerms config pulled anc fin).newKeySlack + 1) ≤
      ∑ v ∈ B, (events.map (Internal.syncDebit v.toNat)).sum := by
    have := Finset.card_nsmul_le_sum B
      (fun v : ValidatorIndex => (events.map (Internal.syncDebit v.toNat)).sum)
      ((pinTerms config pulled anc fin).newKeySlack + 1) fun v member => seats v member
    simpa [smul_eq_mul] using this
  have seatsEq : (pinTerms config pulled anc fin).newKeySeats =
      ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
        preset.SLOTS_PER_EPOCH.toNat * preset.SYNC_COMMITTEE_SIZE.toNat *
          PinTerms.syncEnvelope preset ((getTotalActiveBalance pulled).toOption.getD 0).toNat /
            max 1 (pinTerms config pulled anc fin).newKeySlack := rfl
  rw [seatsEq, Nat.le_div_iff_mul_le (lt_max_of_lt_left Nat.one_pos)]
  have epochs : (getCurrentEpoch counted).toNat + 1 - (getCurrentEpoch fin).toNat ≤
      (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := by have := h.near; omega
  have window := Nat.mul_le_mul_right
    (PinTerms.syncEnvelope preset ((getTotalActiveBalance pulled).toOption.getD 0).toNat)
    (Nat.mul_le_mul_right preset.SYNC_COMMITTEE_SIZE.toNat
      (Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat epochs))
  have unit : max 1 (pinTerms config pulled anc fin).newKeySlack ≤
      (pinTerms config pulled anc fin).newKeySlack + 1 := by omega
  calc B.card * max 1 (pinTerms config pulled anc fin).newKeySlack
      ≤ B.card * ((pinTerms config pulled anc fin).newKeySlack + 1) := Nat.mul_le_mul_left _ unit
    _ ≤ _ := each
    _ ≤ _ := debits
    _ ≤ _ := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using window

/-- The keys that C's branch charges are few, if each is activated by R's epoch and exits by C. -/
theorem charged_count_of
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to C, and `S` is a set of keys.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (S : Finset ValidatorIndex)
    -- At C, each key of `S` has an activation epoch at most R's epoch.
    (keys : ∀ v ∈ S, (∀ c, counted.validators.data[v.toNat]? = some c →
        c.activationEpoch.toNat ≤ (getCurrentEpoch pulled).toNat) ∧
      -- Each charge of the key on C's run assigns an exit epoch at most C's epoch.
      (∀ c ∈ tailC.departureCharges, c.index = v.toNat →
        c.epoch ≤ (getCurrentEpoch counted).toNat) ∧
      -- C's run has a departure charge of the key.
      ∃ c ∈ tailC.departureCharges, c.index = v.toNat) :
    -- The size of `S` is at most the queue count of large charges, low keys and keys losing seats.
    S.card ≤ (pinTerms config pulled anc fin).queueKeys := by
  -- Large charges spend at least the minimum departure charge per key.
  --
  -- Small charges can be counted without reading R's exit flag.
  --
  -- Before Electra the budget pays a cap for each charge, so the charges alone bound the keys.
  classical
  by_cases electra : .pectra ≤ fork
  swap
  · have few := Internal.card_charged_le_pre h (Nat.lt_of_not_le electra) tailC S
      fun v member => by
        obtain ⟨-, epochLe, c, inRun, index⟩ := keys v member
        exact ⟨c, inRun, index, epochLe c inRun index⟩
    rw [Internal.queueKeys_unfold]
    omega
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨events, replayed⟩ := (fromFin.append tailC).balanceEvents_ok_any_fork
    (getCurrentEpoch pulled).toNat
  have big := Internal.card_big_charges_le h tailC S
  set small := S.filter fun v => ¬ (pinTerms config pulled anc fin).exitFloor ≤
    Internal.exitQ tailC v.toNat with hSmall
  have claim : ∀ v ∈ small, (pinTerms config pulled anc fin).lowB v.toNat = true ∨
      (pinTerms config pulled anc fin).newKeySlack < (events.map (Internal.syncDebit v.toNat)).sum
        := by
    intro v member
    obtain ⟨inS, notBig⟩ := Finset.mem_filter.mp member
    obtain ⟨activatedBy, epochLe, charged⟩ := keys v inS
    exact small_charge_claim h electra fromFin tailC replayed v activatedBy epochLe charged
      (Nat.lt_of_not_ge notBig)
  have seats := card_seat_keys_le h fromFin tailC replayed
    (small.filter fun v => ¬ (pinTerms config pulled anc fin).lowB v.toNat = true) (by
      intro v member
      obtain ⟨inSmall, notLow⟩ := Finset.mem_filter.mp member
      exact (claim v inSmall).resolve_left notLow)
  have lows : (small.filter fun v => (pinTerms config pulled anc fin).lowB v.toNat = true).card ≤
      (pinTerms config pulled anc fin).lowKeys := by
    rw [Internal.lowKeys_eq]
    have count := voters_sum_le (voters := small.filter fun v =>
        (pinTerms config pulled anc fin).lowB v.toNat = true)
      (positions := (pinTerms config pulled anc fin).positions.filter fun i =>
        (pinTerms config pulled anc fin).lowB i = true) (fun _ => 1) (fun v member => by
      have low := (Finset.mem_filter.mp member).2
      obtain ⟨w, found⟩ := Internal.lowB_found config pulled anc fin low
      exact Internal.mem_positions_filter config pulled anc fin found low)
    simpa using count
  have coverSmall : small ⊆
      (small.filter fun v => (pinTerms config pulled anc fin).lowB v.toNat = true) ∪
        (small.filter fun v => ¬ (pinTerms config pulled anc fin).lowB v.toNat = true) := by
    intro v member
    by_cases low : (pinTerms config pulled anc fin).lowB v.toNat = true
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member, low⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, low⟩)
  have coverS : S ⊆ (S.filter fun v => (pinTerms config pulled anc fin).exitFloor ≤
      Internal.exitQ tailC v.toNat) ∪ small := by
    intro v member
    by_cases large : (pinTerms config pulled anc fin).exitFloor ≤ Internal.exitQ tailC v.toNat
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member, large⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, large⟩)
  have splitS := (Finset.card_le_card coverS).trans (Finset.card_union_le _ _)
  have splitSmall := (Finset.card_le_card coverSmall).trans (Finset.card_union_le _ _)
  rw [Internal.queueKeys_unfold]
  omega

/-- The previous-only keys that C's branch charges are few.

Each is activated by R's epoch, since it is active in the epoch before C's. -/
private theorem charged_count (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) :
    ((previousOnlyKeys counted V).filter fun v => ∃ c ∈ tailC.departureCharges, c.index =
        v.toNat).card ≤
      (pinTerms config pulled anc fin).queueKeys := by
  refine Internal.charged_count_of h tailC _ fun v member => ?_
  obtain ⟨inK5, charged⟩ := Finset.mem_filter.mp member
  refine ⟨fun c foundC => ?_, charge_epoch_le_of_previousOnlyKeys h tailC inK5, charged⟩
  obtain ⟨u, foundU, activeBefore, -⟩ := previousOnlyKeys_previous_only h inK5
  obtain rfl : u = c := Option.some.inj (foundU.symm.trans foundC)
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeBefore
  have low := UInt64.le_iff_toNat_le.mp activeBefore.1
  have previous := getPreviousEpoch_toNat counted
  have near := h.near
  omega

/-- Each credited previous-only key counts at weight three and needs two extra rounding bands.

The bound separates scheduled exits seen by R from exits that start on C's branch. -/
theorem budget_exitingBands (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ) :
    2 * (∑ v ∈ (previousOnlyKeys counted V), Internal.bandC tailC highC v.toNat) ≤
      (pinTerms config pulled anc fin).exitingBands :=
  Internal.two_bands_le_exitingBands config pulled anc fin counted V tailC highC
    (fun _ member flag _ => previousOnlyKeys_charged h tailC member flag)
        (charged_count h tailC)

/-- The queue budget covers the rise after departure charges on C's branch.

It covers keys counted in C's quorum but inactive at C and outside the voter set. -/
theorem budget_queueRise (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ) :
    3 * (∑ v ∈ (previousOnlyKeys counted V) with ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        Internal.riseQ tailC highC v.toNat) ≤
      (pinTerms config pulled anc fin).queueRise := by
  classical
  rw [Internal.queueRise_unfold]
  have finalized := UInt64.le_iff_toNat_le.mp h.finalized
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have near := h.near
  have later := UInt64.le_iff_toNat_le.mp h.later
  by_cases tight : (pinTerms config pulled anc fin).tight = true
  · simp only [tight, ↓reduceIte]
    have tightLe : (pinTerms config pulled anc fin).depth ≤ 1 + preset.MAX_SEED_LOOKAHEAD.toNat :=
      of_decide_eq_true tight
    have depthEq : (pinTerms config pulled anc fin).depth =
        (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
    rw [depthEq] at tightLe
    have none : ∀ v ∈ (previousOnlyKeys counted V).filter
        (fun v => ∃ c ∈ tailC.departureCharges, c.index = v.toNat),
        Internal.riseQ tailC highC v.toNat = 0 := by
      intro v member
      apply Internal.riseQ_eq_zero
      intro c charged same
      have inside := charge_epoch_le_of_previousOnlyKeys h tailC (Finset.mem_filter.mp member).1 c
        charged same
      have far : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c.epoch :=
        DirectSafety.Run.departureCharges_epoch_ge_start_of_indexable tailC
          (.inl (h.beforePq))
          (Run.steps_indexable tailC h.countedIndexable) c charged
      omega
    rw [Finset.sum_eq_zero none]
    simp
  · simp only [tight, Bool.false_eq_true, ↓reduceIte]
    have sumEq := Finset.sum_filter_ne_zero
      (s := (previousOnlyKeys counted V).filter fun v => ∃ c ∈ tailC.departureCharges, c.index =
          v.toNat)
      (f := fun v : ValidatorIndex => Internal.riseQ tailC highC v.toNat)
    have each := Finset.sum_le_card_nsmul
      (((previousOnlyKeys counted V).filter fun v => ∃ c ∈ tailC.departureCharges, c.index =
        v.toNat).filter
          fun v => Internal.riseQ tailC highC v.toNat ≠ 0)
      (fun v : ValidatorIndex => Internal.riseQ tailC highC v.toNat)
      (preset.upwardBand + (pinTerms config pulled anc fin).depth *
        (pinTerms config pulled anc fin).gainRateMax)
      fun v _ => Internal.riseQ_le h tailC highC v.toNat
    have count := (Finset.card_le_card (Finset.filter_subset
      (fun v : ValidatorIndex => Internal.riseQ tailC highC v.toNat ≠ 0)
      ((previousOnlyKeys counted V).filter fun v => ∃ c ∈ tailC.departureCharges, c.index =
        v.toNat))).trans
      (charged_count h tailC)
    rw [smul_eq_mul] at each
    rw [← sumEq]
    calc _ ≤ 3 * ((((previousOnlyKeys counted V).filter fun v =>
            ∃ c ∈ tailC.departureCharges, c.index = v.toNat).filter
          fun v => Internal.riseQ tailC highC v.toNat ≠ 0).card *
        (preset.upwardBand + (pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).gainRateMax)) := Nat.mul_le_mul_left _ each
      _ ≤ _ := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ count)

/-- The scheduled-exit budget covers the rise of previous-only keys whose exit R can see. -/
theorem budget_exitingRise
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) :
    -- The first sum takes the previous-only keys without a departure charge on C's run.
    (∑ v ∈ (previousOnlyKeys counted V) with ¬ ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        (pinTerms config pulled anc fin).rise v.toNat) +
      -- The second sum takes the joined keys that the pin marks as exiting.
      (∑ v ∈ (joinedKeys pulled counted) with (pinTerms config pulled anc fin).exitingB v.toNat =
        true,
        (pinTerms config pulled anc fin).rise v.toNat) ≤
      -- The rises of the two sums are at most the scheduled-exit budget.
      (pinTerms config pulled anc fin).exitingRise := by
  classical
  have exitingRise : (pinTerms config pulled anc fin).exitingRise =
      ∑ i ∈ (pinTerms config pulled anc fin).positions with
        (pinTerms config pulled anc fin).exitingB i = true,
        (pinTerms config pulled anc fin).rise i := by
    simp only [pinTerms, decide_eq_true_eq]
  have apart : Disjoint
      ((previousOnlyKeys counted V).filter fun v => ¬ ∃ c ∈ tailC.departureCharges, c.index =
          v.toNat)
      ((joinedKeys pulled counted).filter fun v =>
        (pinTerms config pulled anc fin).exitingB v.toNat = true) := by
    refine Finset.disjoint_left.mpr fun v first second => ?_
    have active := (Finset.mem_filter.mp (Finset.mem_filter.mp second).1).1
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp first).1).2.1 active
  rw [← Finset.sum_union apart, exitingRise]
  refine voters_sum_le (pinTerms config pulled anc fin).rise fun v selected => ?_
  have exiting : (pinTerms config pulled anc fin).exitingB v.toNat = true := by
    rcases Finset.mem_union.mp selected with chosen | chosen
    · exact previousOnlyKeys_exiting_of_not_charged h tailC (Finset.mem_filter.mp chosen).1
        (Finset.mem_filter.mp chosen).2
    · exact (Finset.mem_filter.mp chosen).2
  have found : ∃ w, pulled.validators.data[v.toNat]? = some w := by
    obtain ⟨-, -, read⟩ := (by simpa only [pinTerms, decide_eq_true_eq] using exiting :
      _ ∧ _ ∧ ((pulled.validators.data[v.toNat]?).map fun w =>
        decide (w.exitEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1)).getD false = true)
    exact Internal.validator_of_flag (.inr read)
  obtain ⟨w, found⟩ := found
  exact Internal.mem_positions_filter config pulled anc fin found exiting

/-- The credits of a set of keys in one event are at most the event's credit limit. -/
theorem sum_keyCredit_le_creditLimit (S : Finset ValidatorIndex) (e : BalanceEvent preset)
    (bounded : e.credits ≤ e.creditLimit) : ∑ v ∈ S, Internal.keyCredit v.toNat e ≤ e.creditLimit :=
      by
  refine Nat.le_trans ?_ bounded
  unfold Internal.keyCredit
  have inj : Set.InjOn (fun v : ValidatorIndex => v.toNat) S := fun a _ b _ same =>
    UInt64.toNat_inj.mp same
  rw [← Finset.sum_image (f := fun i => actualBalanceAt e.after i - actualBalanceAt e.before i)
    inj]
  exact Internal.keys_credits_le _ e

/-- The block credits of one epoch, against the pin's rate on the pulled total.

The rewards of the epoch are at most `54 / 448` of the rate on each active set.

The ratio `54 / 448` comes from the weights 8, 14, 26 and 14 of 64.

The Altair beacon chain specification sets them, §Constants, Incentivization weights.

Each active set is at most the total, which is within three halves of the pulled total. -/
private theorem propN_arith {inc c pi pq a b total T : ℕ} (incPos : 0 < inc)
    (credits : c * 448 ≤ 54 * pi * (a + b)) (prev : pi * a ≤ pq * (total / inc))
    (curr : pi * b ≤ pq * (total / inc)) (band : 2 * total ≤ 3 * T) :
    c * 896 ≤ 324 * (pq * (T / inc)) + 216 * pq := by
  have h1 := Nat.div_mul_le_self total inc
  have h2 := Nat.lt_mul_div_succ T incPos
  have K2 : 2 * (total / inc) ≤ 3 * (T / inc) + 2 := by
    have : 2 * (total / inc) * inc < (3 * (T / inc) + 3) * inc := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have e : c * 448 ≤ 54 * (2 * (pq * (total / inc))) := by
    calc c * 448 ≤ 54 * pi * (a + b) := credits
      _ = 54 * (pi * a + pi * b) := by ring
      _ ≤ _ := by omega
  calc c * 896 = 2 * (c * 448) := by ring
    _ ≤ 2 * (54 * (2 * (pq * (total / inc)))) := by omega
    _ = 108 * (pq * (2 * (total / inc))) := by ring
    _ ≤ 108 * (pq * (3 * (T / inc) + 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ K2)
    _ = 324 * (pq * (T / inc)) + 216 * pq := by ring

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The reward rate and the total at the start of a run in `fin`'s epoch or later are bounded. -/
private theorem start_rates
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A state `m` at the start of a run.
    {m : BeaconState preset fork}
    -- The state `m` is at an epoch of at most one past R's.
    (within : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- The state `m` is reached from `fin`, or it precedes `fin` in the same epoch.
    (link : Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, m⟩) ∨
      ∃ _ : Run config checks ⟨fork, m⟩ ⟨fork, fin⟩, getCurrentEpoch fin = getCurrentEpoch m)
    -- The pin's rate `pq` is the base reward per increment at a total read off R's total.
    {pq : Gwei} (pqOk : getBaseRewardPerIncrement preset
      -- That total is a quarter of R's total when R's total is at least 18 increments.
      (if 18 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          ((getTotalActiveBalance pulled).toOption.getD 0).toNat then
        (getTotalActiveBalance pulled).toOption.getD 0 / 4
      -- Otherwise it is a fifth of an increment.
      else preset.EFFECTIVE_BALANCE_INCREMENT / 5) = .ok pq)
    -- The total active balance of R is `T`.
    {T : Gwei} (pulledOk : getTotalActiveBalance pulled = .ok T)
    -- The total active balance of `m` is `total`.
    {total perIncrement : Gwei} (totalOk : getTotalActiveBalance m = .ok total)
    -- The base reward per increment at that total is `perIncrement`.
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement) :
    -- The rate on the increments active in the previous epoch is at most `pq` on those of `total`.
    perIncrement.toNat * ((∑ i ∈ (getActiveValidatorIndices m (getPreviousEpoch m)).toFinset,
        effectiveAt (⟨fork, m⟩ : ForkedBeaconState preset) i.toNat) /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
      pq.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∧
    -- The rate on the increments active in the current epoch is at most `pq` on those of `total`.
    perIncrement.toNat * ((∑ i ∈ (getActiveValidatorIndices m (getCurrentEpoch m)).toFinset,
        effectiveAt (⟨fork, m⟩ : ForkedBeaconState preset) i.toNat) /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
      pq.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∧
    -- Twice the total of `m` is at most three times R's total.
    2 * total.toNat ≤ 3 * T.toNat := by
  -- A state that precedes `fin` in its epoch reads what `fin` reads.
  rcases link with toMne | ⟨back, same⟩
  · obtain ⟨toM⟩ := toMne
    exact ⟨Internal.rate_of_guard h toM within (Or.inl rfl) pqOk total perIncrement totalOk per,
      Internal.rate_of_guard h toM within (Or.inr rfl) pqOk total perIncrement totalOk per,
      (total_band_of_setting h toM (fun _ => Nat.le_refl _) within totalOk pulledOk).2⟩
  · have current := activeStake_eq_of_same_epoch back same (getCurrentEpoch m)
      (UInt64.le_refl _)
    have previous := activeStake_eq_of_same_epoch back same (getPreviousEpoch m)
      (getPreviousEpoch_le _)
    have previousSame : getPreviousEpoch fin = getPreviousEpoch m := by
      simp only [getPreviousEpoch, same]
    obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
    change total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (∑ i ∈ (getActiveValidatorIndices m (getCurrentEpoch m)).toFinset,
        effectiveAt (⟨fork, m⟩ : ForkedBeaconState preset) i.toNat) at value
    obtain ⟨atFin, atFinOk, atFinValue⟩ := totalActive_exists (s := fin) h.finIndexable (by
      rw [same, current]
      exact Nat.lt_of_le_of_lt (by rw [value]; exact le_max_right _ _) total.toNat_lt)
    simp only [same] at atFinValue
    have amounts : atFin = total := UInt64.toNat_inj.mp (by rw [atFinValue, current, value])
    subst amounts
    have inside : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
      rw [same]
      exact within
    have first := Internal.rate_of_guard h (Run.nil : Run config checks ⟨fork, fin⟩ ⟨fork, fin⟩)
      inside
      (Or.inl rfl) pqOk atFin perIncrement atFinOk per
    have second := Internal.rate_of_guard h (Run.nil : Run config checks ⟨fork, fin⟩ ⟨fork, fin⟩)
      inside
      (Or.inr rfl) pqOk atFin perIncrement atFinOk per
    refine ⟨?_, ?_, (total_band_of_setting h (Run.nil : Run config checks ⟨fork, fin⟩ ⟨fork, fin⟩)
      (fun _ => Nat.le_refl _) inside atFinOk pulledOk).2⟩
    · rw [previousSame, previous] at first
      exact first
    · rw [same, current] at second
      exact second

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The proposer credits of a set of keys over a run inside one epoch of C's branch are bounded.

The ratio `54 / 448` comes from the weights 8, 14, 26 and 14 of 64.

The Altair beacon chain specification sets them, §Constants, Incentivization weights. -/
private theorem propN_epoch_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The horizon is `highC`, `S` is a set of keys and `T` is a total.
    (highC : ℕ) (S : Finset ValidatorIndex) {T : Gwei}
    -- The total active balance of R is `T`.
    (pulledOk : getTotalActiveBalance pulled = .ok T)
    -- Take a state `m`.
    {m : BeaconState preset fork}
    -- A run reaches `m` from the genesis state `g`.
    (toM : Run config checks g ⟨fork, m⟩)
    -- The state `m` is reached from `fin`, or it precedes `fin` in the same epoch.
    (link : Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, m⟩) ∨
      ∃ _ : Run config checks ⟨fork, m⟩ ⟨fork, fin⟩, getCurrentEpoch fin = getCurrentEpoch m)
    -- A state `u`.
    {u : ForkedBeaconState preset}
    -- The run `inner` goes from `m` to `u`, and the run `rest` from `u` to C.
    (inner : Run config checks ⟨fork, m⟩ u) (rest : Run config checks u ⟨fork, counted⟩)
    -- The state `u` is in the epoch of `m`.
    (same : getCurrentEpoch u.state = getCurrentEpoch m) :
    -- The proposer credits of `S` on `inner`, times 896, are at most the bound below.
    (∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ => false) v.toNat highC
      inner)) * 896 ≤
      -- The bound is 324 times the pin's rate on R's increments, plus 216 times that rate.
      324 * ((pinTerms config pulled anc fin).perIncrement *
        (T.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) +
        216 * (pinTerms config pulled anc fin).perIncrement := by
  -- The block steps of the run credit at most `54 / 448` of the rate on the active increments.
  have uFork : u.fork = fork := Internal.fork_eq_of_run inner rest (Nat.le_refl _)
  have within : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch pulled).toNat + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (inner.append rest).chainSteps)) h.near
  obtain ⟨events, replayed, bounded⟩ :=
    Run.balanceEvents_bounded_any_fork toM inner h.genesis highC
  have scan : ∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ => false)
    v.toNat highC
      inner) ≤ sourceCredits .rewards events := by
    have := Internal.creditScan_sum_le S UInt64.toNat (fun s => decide (s = .rewards)) (fun _ =>
      false) highC
      (fun e => e.creditLimit) inner replayed fun e member _ =>
        Internal.sum_keyCredit_le_creditLimit S e (bounded e member).1
    simpa [sourceCredits] using this
  obtain ⟨reads, data⟩ := epoch_credits_data_of_altair inner h.altair same highC replayed
  -- A run with no reads of the rate credits nothing.
  rcases reads with ⟨total, perIncrement, totalOk, per⟩ | ⟨quiet, -⟩
  swap
  · rw [quiet] at scan
    simp [Nat.le_zero.mp scan]
  obtain ⟨credits, -⟩ := data total perIncrement totalOk per
  obtain ⟨pq, pqOk⟩ := Internal.quarter_base_ok h.facts per ((getTotalActiveBalance
    pulled).toOption.getD 0)
  obtain ⟨prev, curr, band⟩ := start_rates h within link pqOk pulledOk totalOk per
  have rate : (pinTerms config pulled anc fin).perIncrement = pq.toNat := by
    show ((getBaseRewardPerIncrement preset
      (if 18 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          ((getTotalActiveBalance pulled).toOption.getD 0).toNat then
        (getTotalActiveBalance pulled).toOption.getD 0 / 4
      else preset.EFFECTIVE_BALANCE_INCREMENT / 5)).toOption.getD 0).toNat = pq.toNat
    rw [pqOk]
    rfl
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have := h.facts.incrementSize
    omega
  rw [rate]
  exact Nat.le_trans (Nat.mul_le_mul_right 896 scan)
    (propN_arith incPos credits prev curr band)

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The proposer credits of a set of keys over a one-epoch segment of C's branch are bounded. -/
private theorem propN_segment_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The horizon is `highC`, `S` is a set of keys and `T` is a total.
    (highC : ℕ) (S : Finset ValidatorIndex) {T : Gwei}
    -- The total active balance of R is `T`.
    (pulledOk : getTotalActiveBalance pulled = .ok T) {s0 : BeaconState preset fork}
    -- A run reaches `s0` from the genesis state `g`.
    {m n : ForkedBeaconState preset} (toS : Run config checks g ⟨fork, s0⟩)
    -- The state `s0` is reached from `fin`, or it precedes `fin` in the same epoch.
    (link : Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, s0⟩) ∨
      ∃ _ : Run config checks ⟨fork, s0⟩ ⟨fork, fin⟩, getCurrentEpoch fin = getCurrentEpoch s0)
    -- The segment may follow a run `head` of its own epoch, whose credits it adds to.
    (head : Run config checks ⟨fork, s0⟩ m) (mid : Run config checks m n)
    -- The run `rest` goes from `n` to C.
    (rest : Run config checks n ⟨fork, counted⟩)
    -- The state `m` is in the epoch of `s0`.
    (sameStart : getCurrentEpoch m.state = getCurrentEpoch s0)
    -- Every step of the segment `mid` starts in the epoch of `m`.
    (starts : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      mid.Contains step → getCurrentEpoch u.state = getCurrentEpoch m.state) :
    -- The proposer credits of `S` on `head` and on `mid`, times 896, are at most the bound below.
    ((∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ => false) v.toNat highC
      head)) + ∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ => false)
        v.toNat
        highC mid)) * 896 ≤
      -- The bound is 324 times the pin's rate on R's increments, plus 216 times that rate.
      324 * ((pinTerms config pulled anc fin).perIncrement *
        (T.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) +
        216 * (pinTerms config pulled anc fin).perIncrement := by
  -- The slot that ends the segment adds no block credit.
  --
  -- So the segment fits as its run before that slot does.
  have mFork : m.fork = fork := Internal.fork_eq_of_run head (mid.append rest) (Nat.le_refl _)
  obtain ⟨mf, ms⟩ := m
  obtain rfl : mf = fork := mFork
  rcases DirectSafety.Apriori.Internal.segment_slot_cases mid starts with same |
    ⟨u, inner, boundary, rfl, uEpoch, -⟩
  · have whole := propN_epoch_le h highC S pulledOk toS link (head.append mid) rest
      (same.trans sameStart)
    simp only [Internal.creditScan_append, Finset.sum_add_distrib] at whole
    exact whole
  · have whole := propN_epoch_le h highC S pulledOk toS link (head.append inner)
      ((Run.nil.snoc (Step.slot boundary)).append rest) (uEpoch.trans sameStart)
    simp only [Internal.creditScan_append, Finset.sum_add_distrib] at whole
    refine Nat.le_trans (Nat.mul_le_mul_right 896 (Nat.add_le_add_left
      (Finset.sum_le_sum fun v _ => ?_) _)) whole
    rw [Internal.creditScan_snoc]
    split <;> simp [Internal.stepCredit]

/-- The whole increments of aligned stakes are at most those of larger stakes on a larger set. -/
private theorem stake_le_base {α : Type} {inc pq : ℕ} {P : Finset ℕ} {f : ℕ → ℕ} {A : Finset α}
    {g : α → ℕ} (e : ℕ → ℕ) (incPos : 0 < inc) (inj : Set.InjOn g A)
    (inside : ∀ a ∈ A, g a ∈ P) (le : ∀ a ∈ A, e (g a) ≤ f (g a)) (dvd : ∀ j, inc ∣ e j) :
    pq * ((∑ a ∈ A, e (g a)) / inc) ≤ ∑ j ∈ P, f j / inc * pq := by
  rw [← Finset.sum_image (f := e) inj]
  have exact : ∑ j ∈ A.image g, e j = inc * ∑ j ∈ A.image g, e j / inc := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Nat.mul_div_cancel' (dvd j)).symm
  rw [exact, Nat.mul_div_cancel_left _ incPos, Finset.mul_sum]
  refine Nat.le_trans (Finset.sum_le_sum fun j member => ?_)
    (Finset.sum_le_sum_of_subset (f := fun j => f j / inc * pq) fun j member => ?_)
  · obtain ⟨a, inA, rfl⟩ := Finset.mem_image.mp member
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (le a inA))
  · obtain ⟨a, inA, rfl⟩ := Finset.mem_image.mp member
    exact inside a inA

/-- The epoch bound of the pin's rate on the pulled total is at most the proposer credit.

The proposer base pays the bound, with an allowance at the rate for one extra increment. -/
private theorem credit_arith {inc pi E T P A : ℕ} (incPos : 0 < inc) (hT : T = max inc E)
    (hP : pi * (E / inc) ≤ P) (hA : 1 ≤ A) :
    (324 * (pi * (T / inc)) + 216 * pi) / 896 ≤ P + A * pi := by
  have one : T / inc ≤ E / inc + 1 := by
    rw [hT]
    rcases le_total inc E with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h, Nat.div_self incPos]; exact Nat.le_add_left _ _
  have mul : pi * (T / inc) ≤ pi * (E / inc) + pi := by
    calc pi * (T / inc) ≤ pi * (E / inc + 1) := Nat.mul_le_mul_left _ one
      _ = _ := by ring
  have A1 : pi ≤ A * pi := Nat.le_mul_of_pos_left _ hA
  refine Nat.div_le_of_le_mul ?_
  nlinarith

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- C's proposer credits to any set of keys, with the sync part of the bound, are bounded. -/
theorem proposer_rewards_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run reaches a state `b` from the genesis state `g`.
    {b : BeaconState preset fork} (toB : Run config checks g ⟨fork, b⟩)
    -- The state `b` is reached from `fin`, or it precedes `fin` in the same epoch.
    (link : Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, b⟩) ∨
      ∃ _ : Run config checks ⟨fork, b⟩ ⟨fork, fin⟩, getCurrentEpoch fin = getCurrentEpoch b)
    -- The credits start at `b`, so they include the run `pre` from `b` to the split.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The split is in the epoch of `b`.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- C's run goes from the split to C, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    (S : Finset ValidatorIndex) :
    -- The proposer credits of `S` from `b` to C are added to the next term.
    (∑ v ∈ S, Internal.propN (pre.append tailC) highC v.toNat) +
        -- That term is the window's depth times the sync part of the proposer credit.
        (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).syncProposer ≤
      -- The bound is the proposer credit of each epoch of the window.
      (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).proposerCredit := by
  -- The credits of each epoch are cut over the blocks, and the split's epoch is cut once from `b`.
  --
  -- So the flag rewards of its epoch pass are not read.
  obtain ⟨T, pulledOk⟩ := h.pulledTotal
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨toPulled⟩ := h.toPulled
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have := h.facts.incrementSize
    omega
  obtain ⟨B, hB⟩ : ∃ B, B = (324 * ((pinTerms config pulled anc fin).perIncrement *
      (T.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) +
        216 * (pinTerms config pulled anc fin).perIncrement) / 896 := ⟨_, rfl⟩
  -- the credits of `pre` are those of one epoch run, so they fit one epoch's bound
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards))
    (fun _ => false) v.toNat highC pre) := ⟨_, rfl⟩
  have first : P ≤ B := by
    have one := propN_segment_le h highC S pulledOk toB link pre
      (Run.nil : Run config checks ⟨fork, split⟩ ⟨fork, split⟩) tailC sameEpoch
      (fun step member => by cases member)
    rw [hB, hP]
    refine (Nat.le_div_iff_mul_le (by norm_num)).mpr (Nat.le_trans ?_ one)
    simp only [Internal.creditScan_nil, Finset.sum_const_zero, Nat.add_zero]
    exact Nat.le_refl _
  have cut := run_cuts_of_additive_any_fork tailC (fun _ => True)
    (fun r => ∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ => false)
      v.toNat highC
      r)) (fun i => if i = 0 then B - P else B)
    (fun pre post _ => by simp only [Internal.creditScan_append, Finset.sum_add_distrib])
    (fun _ _ _ _ => trivial)
    (fun {m n} toM mid rest starts _ => by
      obtain ⟨mf, ms⟩ := m
      obtain rfl : fork = mf := (Internal.fork_eq_of_run toM (mid.append rest) (Nat.le_refl _)).symm
      by_cases e : getCurrentEpoch ms = getCurrentEpoch split
      · -- the segment is in the split's epoch, so it adds to the credits of `pre`
        have index : ix (⟨fork, split⟩ : ForkedBeaconState preset) ⟨fork, ms⟩ = 0 := by
          simp only [ix, e]
          omega
        simp only [index, ↓reduceIte]
        have one := propN_segment_le h highC S pulledOk toB link (pre.append toM) mid rest
          (by simpa only [sameEpoch] using e) starts
        have again : P ≤ ∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ =>
          false)
            v.toNat highC (pre.append toM)) := by
          rw [hP]
          exact Finset.sum_le_sum fun v _ => by
            rw [Internal.creditScan_append]
            exact Nat.le_add_right _ _
        have bound : P + ∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ =>
          false)
            v.toNat highC mid) ≤ B := by
          rw [hB]
          exact (Nat.le_div_iff_mul_le (by norm_num)).mpr
            (Nat.le_trans (Nat.mul_le_mul_right 896 (Nat.add_le_add_right again _)) one)
        omega
      · have later : getCurrentEpoch split < getCurrentEpoch ms :=
          UInt64.lt_of_le_of_ne (currentEpoch_le_of_chainSteps toM.chainSteps) (Ne.symm e)
        have index : ix (⟨fork, split⟩ : ForkedBeaconState preset) ⟨fork, ms⟩ ≠ 0 := by
          have := UInt64.lt_iff_toNat_lt.mp later
          simp only [ix]
          omega
        simp only [index, ↓reduceIte]
        rw [hB]
        have one := propN_segment_le h highC S pulledOk ((toFin.append fromFin).append toM)
          (Or.inl ⟨fromFin.append toM⟩) (Run.nil : Run config checks ⟨fork, ms⟩ ⟨fork, ms⟩) mid
          rest rfl starts
        simp only [Internal.creditScan_nil, Finset.sum_const_zero, Nat.zero_add] at one
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr one)
    (ix ⟨fork, split⟩ ⟨fork, counted⟩ + 1) (fun step member => steps_before_end tailC step member)
  have total : ∀ t : ℕ, ((List.range (t + 1)).map
      (fun i => if i = 0 then B - P else B)).sum + P ≤ (t + 1) * B := by
    intro t
    induction t with
    | zero => simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ↓reduceIte, Nat.add_zero, Nat.zero_add]; omega
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.succ_ne_zero t, ↓reduceIte] at ih ⊢
      have : (t + 1 + 1) * B = (t + 1) * B + B := by ring
      omega
  have joined : ∑ v ∈ S, Internal.propN (pre.append tailC) highC v.toNat =
      P + ∑ v ∈ S, (Internal.creditScan (fun s => decide (s = .rewards)) (fun _ => false) v.toNat
        highC
        tailC) := by
    rw [hP, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => Internal.creditScan_append _ _ _ _ pre tailC
  have depth : ix ⟨fork, split⟩ ⟨fork, counted⟩ + 1 ≤ (pinTerms config pulled anc fin).depth := by
    have fin' := UInt64.le_iff_toNat_le.mp h.finalized
    have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
    have near := h.near
    show _ ≤ (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat
    simp only [ix]
    omega
  have credit : B + (pinTerms config pulled anc fin).syncProposer ≤
      (pinTerms config pulled anc fin).proposerCredit := by
    obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok pulledOk)
    rw [hB]
    simp only [pinTerms]
    refine Nat.add_le_add_right (credit_arith incPos value ?_ ?_) _
    · refine stake_le_base (g := UInt64.toNat) (fun j => balanceAt pulled j) incPos
        (fun a _ b _ same => UInt64.toNat_inj.mp same) (fun a member => ?_)
        (fun a _ => Nat.le_trans (Nat.le_add_right _ _) (le_max_left _ _)) fun j =>
          Nat.dvd_of_mod_eq_zero (((toFin.append (fromFin.append toPulled)).invariant
            h.genesis.invariant).effective_aligned h.aligned j)
      obtain ⟨w, found, active⟩ := (mem_getActiveValidatorIndices_of_indexable
        h.pulledIndexable).mp (List.mem_toFinset.mp member)
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      have exit := UInt64.lt_iff_toNat_lt.mp active.2
      have fin' := UInt64.le_iff_toNat_le.mp h.finalized
      have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
      exact Internal.mem_positions_filter config pulled anc fin found (by simp [found]; omega)
    · have slots := h.twoSlots
      have two : 2 ≤ (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := by
        have := UInt64.le_iff_toNat_le.mp h.finalized
        have := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
        omega
      -- The first of the credited keys' slots is one of the terms of `attesterExcess`.
      iterate 4 refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      refine Nat.le_trans ?_ (Nat.le_add_left _ _)
      iterate 3 refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      exact Nat.le_trans (by decide) (Nat.mul_le_mul two slots)
  calc _ ≤ (ix ⟨fork, split⟩ ⟨fork, counted⟩ + 1) * B +
        (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).syncProposer :=
      Nat.add_le_add_right (by
        rw [joined]
        have := total (ix ⟨fork, split⟩ ⟨fork, counted⟩)
        omega) _
    _ ≤ (pinTerms config pulled anc fin).depth * B +
        (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).syncProposer :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ depth) _
    _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ credit

/-- Counting the due entries gives the consolidation queue's contribution. -/
theorem dueAt_eq (X : BeaconState preset fork) (high : ℕ) (T : Finset ValidatorIndex) :
    Internal.dueAt X high T = (Internal.dueList X high T).length := rfl

/-- The caps of the due entries of two disjoint sets of targets add up. -/
private theorem dueList_sum_union (X : BeaconState preset fork)
    (high : ℕ) {A B : Finset ValidatorIndex} (disjoint : Disjoint A B) (f : Validator → ℕ) :
    ((Internal.dueList X high (A ∪ B)).map f).sum =
      ((Internal.dueList X high A).map f).sum + ((Internal.dueList X high B).map
        f).sum := by
  -- Each entry adds the value of its source when the source passes the test, else nothing.
  have perEntry : ∀ (M : List PendingConsolidation)
      (look : PendingConsolidation → Option Validator) (ok : Validator → Bool),
      (((M.filterMap look).filter ok).map f).sum =
        (M.map fun c => (((look c).filter ok).map f).getD 0).sum := by
    intro M look ok
    induction M with
    | nil => rfl
    | cons c M ih =>
      cases found : look c with
      | none => simp [found, ih]
      | some w => by_cases keep : ok w = true <;> simp [found, keep, ih, Option.filter]
  unfold Internal.dueList
  by_cases electra : .pectra ≤ fork
  swap
  · simp [electra]
  simp only [electra, ↓reduceDIte]
  rw [perEntry, perEntry, perEntry]
  have := Internal.sum_filter_or (X.pendingConsolidations electra).data.toList
    (fun c => decide (c.targetIndex ∈ A)) (fun c => decide (c.targetIndex ∈ B))
    (by
      rintro c ⟨ha, hb⟩
      simp only [decide_eq_true_eq] at ha hb
      exact Finset.disjoint_left.mp disjoint ha hb)
    (fun c => ((((X.validators.data[c.sourceIndex.toNat]?).filter fun v =>
      !v.slashed && decide (v.withdrawableEpoch.toNat ≤ high + 1)).map f).getD 0))
  simpa [Finset.mem_union, Bool.decide_or] using this

/-- The due entries of two disjoint sets of targets number as many as those of their union. -/
private theorem dueList_length_union (X : BeaconState preset fork)
    (high : ℕ) {A B : Finset ValidatorIndex} (disjoint : Disjoint A B) :
    (Internal.dueList X high (A ∪ B)).length =
      (Internal.dueList X high A).length + (Internal.dueList X high B).length := by
  have := dueList_sum_union X high disjoint (fun _ => 1)
  simpa using this

/-- A later horizon keeps at least the stake of an earlier one. -/
theorem dueList_sum_mono (X : BeaconState preset fork) {high high' : ℕ} (later : high ≤ high')
    (T : Finset ValidatorIndex) (f : Validator → ℕ) :
    ((Internal.dueList X high T).map f).sum ≤ ((Internal.dueList X high' T).map
      f).sum := by
  unfold Internal.dueList
  by_cases electra : .pectra ≤ fork
  swap
  · simp [electra]
  simp only [electra, ↓reduceDIte]
  have sub : List.Sublist
      ((((X.pendingConsolidations electra).data.toList.filter fun c =>
        decide (c.targetIndex ∈ T)).filterMap fun c =>
      X.validators.data[c.sourceIndex.toNat]?).filter
        (fun v => !v.slashed && decide (v.withdrawableEpoch.toNat ≤ high + 1)))
      ((((X.pendingConsolidations electra).data.toList.filter fun c =>
        decide (c.targetIndex ∈ T)).filterMap fun c =>
      X.validators.data[c.sourceIndex.toNat]?).filter
        (fun v => !v.slashed && decide (v.withdrawableEpoch.toNat ≤ high' + 1))) := by
    refine List.monotone_filter_right _ fun b hb => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    exact ⟨hb.1, by omega⟩
  exact (sub.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- A later horizon keeps at least the entries of an earlier one. -/
private theorem dueList_length_mono (X : BeaconState preset fork)
    {high high' : ℕ} (later : high ≤ high') (T : Finset ValidatorIndex) :
    (Internal.dueList X high T).length ≤ (Internal.dueList X high' T).length := by
  simpa using Internal.dueList_sum_mono X later T fun _ => 1

/-- More targets keep at least the entries of fewer. -/
private theorem dueList_length_subset (X : BeaconState preset fork)
    (high : ℕ) {A B : Finset ValidatorIndex} (sub : A ⊆ B) :
    (Internal.dueList X high A).length ≤ (Internal.dueList X high B).length := by
  unfold Internal.dueList
  by_cases electra : .pectra ≤ fork
  swap
  · simp [electra]
  simp only [electra, ↓reduceDIte]
  refine (((List.monotone_filter_right _ fun c hc => ?_).filterMap _).filter _).length_le
  simp only [decide_eq_true_eq] at hc ⊢
  exact sub hc

/-- The due entries of any targets have at most the stake of all entries read at that horizon. -/
theorem dueList_sum_le_all (X : BeaconState preset fork) (electra : .pectra ≤ fork)
    (high : ℕ) (T : Finset ValidatorIndex) (f : Validator → ℕ) :
    ((Internal.dueList X high T).map f).sum ≤
      ((((((X.pendingConsolidations electra).data.toList.filterMap fun c =>
        X.validators.data[c.sourceIndex.toNat]?).filter fun v =>
          !v.slashed && decide (v.withdrawableEpoch.toNat ≤ high + 1)).map f)).sum) := by
  unfold Internal.dueList
  simp only [electra, ↓reduceDIte]
  refine (List.Sublist.map f ?_).sum_le_sum fun _ _ => Nat.zero_le _
  exact (List.filter_sublist.filterMap _).filter _

/-- A whistleblower's share of an amount is at most the amount.

The quotient is at least thirty, so a share of `33/300` of the amount, rounded up, fits. -/
theorem wShare_le (facts : PinPresetFacts preset) (x : ℕ) : Internal.wShare preset fork x ≤ x := by
  have quotient := facts.whistleblower fork
  unfold Internal.wShare
  generalize (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat = W at *
  have pos : 0 < 10 * W := by omega
  refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul pos).mpr ?_)
  have big : 33 * x ≤ 10 * W * x := Nat.mul_le_mul_right _ (by omega)
  have two : (x + 1) * (10 * W) = 10 * W * x + 10 * W := by ring
  show 33 * x + 10 * W - 1 < (x + 1) * (10 * W)
  omega

/-- The due entries of a set of targets are those of its keys.

Each entry names one target. -/
private theorem dueAt_sum (X : BeaconState preset fork) (high : ℕ)
    (T : Finset ValidatorIndex) : ∑ v ∈ T, Internal.dueAt X high {v} = Internal.dueAt X high T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Internal.dueAt_eq X high]
    simp [Internal.dueList]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Internal.dueAt_eq X high, Internal.dueAt_eq X high,
      Internal.dueAt_eq X high, show insert a s = {a} ∪ s from rfl,
      dueList_length_union X high (Finset.disjoint_singleton_left.mpr ha)]

/-- The band of a key is its upward band for each due entry that names it, and these add over keys.

The due entries of a set of targets are the due entries of its keys. -/
theorem bandX_sum (X : BeaconState preset fork) (high : ℕ)
    (T : Finset ValidatorIndex) :
    ∑ v ∈ T, Internal.bandX X high v.toNat = preset.upwardBand * Internal.dueAt X high T := by
  classical
  have single (v : ValidatorIndex) :
      Internal.bandX X high v.toNat = preset.upwardBand * Internal.dueAt X high {v} := by
    simp [Internal.bandX]
  simp only [single]
  rw [← Finset.mul_sum, dueAt_sum X high T]

/-- No key is in two of the staying, the previous-only and the joined keys and `V`. -/
theorem classes_disjoint (h : Setting config checks g split fin pulled anc counted V) :
    Disjoint (stayingKeys pulled counted V) (previousOnlyKeys counted V) ∧
    Disjoint (stayingKeys pulled counted V) (joinedKeys pulled counted) ∧
    Disjoint (previousOnlyKeys counted V) (joinedKeys pulled counted) ∧
    Disjoint V (stayingKeys pulled counted V) ∧ Disjoint V (previousOnlyKeys counted V) ∧
    Disjoint V (joinedKeys pulled counted) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine Finset.disjoint_left.mpr fun v a b => ?_
  · simp only [stayingKeys, previousOnlyKeys, Finset.mem_filter] at a b
    exact b.2.1 a.1
  · simp only [stayingKeys, joinedKeys, Finset.mem_filter] at a b
    exact b.2.2 a.2.1
  · simp only [previousOnlyKeys, joinedKeys, Finset.mem_filter] at a b
    exact a.2.1 b.1
  · simp only [stayingKeys, Finset.mem_filter] at b
    exact b.2.2.2 a
  · simp only [previousOnlyKeys, Finset.mem_filter] at b
    exact b.2.2 a
  · simp only [joinedKeys, Finset.mem_filter] at b
    exact b.2.2 (h.voting v a).1

/-- A staying, previous-only or joined key is in C's quorum. -/
theorem classes_mem_countedQuorum {v : ValidatorIndex}
    (member : v ∈ stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled
        counted)
      : v ∈ countedQuorum counted := by
  simp only [Finset.mem_union] at member
  rcases member with (h4 | h5) | h6
  · simp only [stayingKeys, Finset.mem_filter] at h4
    exact h4.2.2.1
  · simp only [previousOnlyKeys, Finset.mem_filter] at h5
    exact h5.1
  · simp only [joinedKeys, Finset.mem_filter] at h6
    exact h6.2.1

/-- A staying, previous-only or joined key is in C's quorum.

So it is unslashed at C. -/
theorem classes_unslashed {v : ValidatorIndex}
    (member : v ∈ stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled
        counted)
      :
    slashedFlagAt counted v.toNat ≠ some true := by
  have inQ := classes_mem_countedQuorum member
  intro slashed
  simp only [countedQuorum, quorumVoters, Finset.mem_filter] at inQ
  have unslashed := inQ.2
  unfold slashedFlagAt at slashed
  rw [slashed] at unslashed
  simp at unslashed

/-- The keys slashed at C and not at the split are in no class of C's quorum, and not in `V`. -/
theorem newlySlashed_disjoint (h : Setting config checks g split fin pulled anc counted V) :
    Disjoint (stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled counted)
      (newlySlashed pulled counted split) ∧
    Disjoint V (newlySlashed pulled counted split) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hk hs
    simp only [newlySlashed, Finset.mem_filter] at hs
    exact Internal.classes_unslashed hk hs.2.1
  · rw [Finset.disjoint_left]
    intro v hv hs
    simp only [newlySlashed, Finset.mem_filter] at hs
    have unslashed := (h.voting v hv).2
    rw [hs.2.1] at unslashed
    simp at unslashed

/-- The keys created after the split's registry and slashed at C are in no other class.

They are slashed at C, so they are not in C's quorum or in `V`.

They are absent at the split, so they are not newly slashed keys. -/
theorem createdSlashed_disjoint (h : Setting config checks g split fin pulled anc counted V) :
    Disjoint (stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled counted
        ∪
      newlySlashed pulled counted split)
      (createdSlashed counted split) ∧ Disjoint V (createdSlashed counted split) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hk hc
    simp only [createdSlashed, Finset.mem_filter] at hc
    rcases Finset.mem_union.mp hk with quorum | created
    · exact Internal.classes_unslashed quorum hc.2.2
    · simp only [newlySlashed, Finset.mem_filter] at created
      have absent : slashedFlagAt split v.toNat = none := by
        simp only [slashedFlagAt, Option.map_eq_none_iff]
        exact Array.getElem?_eq_none hc.2.1
      rw [absent] at created
      cases created.2.2
  · rw [Finset.disjoint_left]
    intro v hv hc
    simp only [createdSlashed, Finset.mem_filter] at hc
    have unslashed := (h.voting v hv).2
    rw [hc.2.2] at unslashed
    simp at unslashed

/-- A key that a run credits.

A block step credits it, or a pending-deposit pass does.

Before Electra, a block deposit credits it too. -/
def creditedKey {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high : ℕ) (v : ValidatorIndex) : Bool :=
  decide (0 < Internal.grossScan v.toNat high tail +
    (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat high tail) +
    Internal.topUpScan tail high v.toNat)

/-- The gain budget counts one unit per credited-key slot and two more per exiting or queue key. -/
theorem creditUnits_eq (config : Config) (pulled anc fin : BeaconState preset fork) :
    -- For some count `N` of slots, the budget is one gain unit per slot and two per exiting key.
    ∃ N : ℕ, (pinTerms config pulled anc fin).creditUnits =
        (N + 2 * (((pinTerms config pulled anc fin).positions.filter fun i =>
          (pinTerms config pulled anc fin).exitingB i = true).card +
            -- Each queue key adds two gain units too.
            (pinTerms config pulled anc fin).queueKeys)) *
          (pinTerms config pulled anc fin).unitGain ∧
      -- The count `N` is at least the proposers, seats and deposit recipients of the window.
      (pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat +
        ((pinTerms config pulled anc fin).depth /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2) *
            preset.SYNC_COMMITTEE_SIZE.toNat +
        (pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).depositRecipients +
        -- The count `N` also covers the seat units of R's branch and the shared segment.
        ((pinTerms config pulled anc fin).depth /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat +
            ((pinTerms config pulled anc fin).depthFin /
              max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2)) *
          preset.SYNC_COMMITTEE_SIZE.toNat ≤ N := by
  dsimp only [pinTerms]
  simp only [decide_eq_true_eq]
  exact ⟨_, rfl, by omega⟩

/-- The keys that a sync aggregate debits on the shared segment or R's branch fit the seat units. -/
theorem debit_keys_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's branch runs from the split to R.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The horizon of the recorded events.
    (high : ℕ)
    -- The balance events of R's branch and of the shared segment.
    {events eventsF : List (BalanceEvent preset)}
    -- R's branch records `events` up to the horizon.
    (replayed : tail.balanceEvents high = .ok events)
    -- The shared segment records `eventsF` up to the horizon.
    (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- Two sets `A` and `B` of keys.
    (A B : Finset ValidatorIndex)
    -- Each key of `A` has a sync debit on the shared segment.
    (debitsF : ∀ v ∈ A, 0 < Internal.syncD eventsF v.toNat)
    -- Each key of `B` has a sync debit on R's branch.
    (debitsR : ∀ v ∈ B, 0 < Internal.syncD
      events v.toNat) :
    -- The number of keys in `A` or `B` is at most the seats of the periods that the runs touch.
    (A ∪ B).card ≤ ((pinTerms config pulled anc fin).depth /
      max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat +
        ((pinTerms config pulled anc fin).depthFin /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2)) *
      preset.SYNC_COMMITTEE_SIZE.toNat := by
  classical
  obtain ⟨eventsC, replayedC⟩ := tailC.balanceEvents_ok_any_fork high
  have inj : Function.Injective fun v : ValidatorIndex => v.toNat := fun a b same =>
    UInt64.toNat_inj.mp same
  have union := Internal.seat_union_card h fromFin tail tailC high high replayed replayedF
      replayedC
    (A.image fun v => v.toNat) (B.image fun v => v.toNat)
    (fun i hi => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      have := debitsF v hv
      simp only [Internal.syncD, List.map_append, List.sum_append] at this ⊢
      omega)
    (fun i hi => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      exact debitsR v hv)
  rw [← Finset.image_union, Finset.card_image_of_injective _ inj] at union
  have finEpoch : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitPulled : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have periods := Nat.add_div_le_div_add_div_add_one
    ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) (getCurrentEpoch fin).toNat
    (max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
  have shift : ((getCurrentEpoch pulled).toNat + 1) /
      max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≤ ((getCurrentEpoch pulled).toNat + 2) /
      max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := Nat.div_le_div_right (by omega)
  rw [Nat.sub_add_cancel (by omega)] at periods
  have depthEq : (pinTerms config pulled anc fin).depth =
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
  have depthFinEq : (pinTerms config pulled anc fin).depthFin =
      (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
  refine union.trans ?_
  have nonneg := Nat.zero_le (((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) /
    max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
  rw [depthEq, depthFinEq, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The credited keys of a set fit the credited-key slots of the window. -/
theorem credited_slots_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The horizon of C's run.
    (highC : ℕ)
    -- A set `T` of keys, each a position of C's registry.
    (T : Finset ValidatorIndex) (inside : ∀ v ∈ T, v.toNat < counted.validators.data.size) :
    -- The keys of `T` that C's run credits up to `highC` are at most the slots below.
    (T.filter fun v => Internal.creditedKey tailC highC v = true).card ≤
      -- The slots are the proposers, the seats and the deposit recipients of the window.
      (pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat +
        ((pinTerms config pulled anc fin).depth /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2) *
            preset.SYNC_COMMITTEE_SIZE.toNat +
        (pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).depositRecipients := by
  -- The count uses the slots of the epochs on C's run.
  classical
  have fit : (T.filter fun v => Internal.creditedKey tailC highC v = true).card ≤
      ((Finset.range counted.validators.data.size).filter fun i =>
        0 < Internal.grossScan i highC tailC +
          (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i highC
            tailC) + Internal.topUpScan tailC highC i).card := by
    refine Finset.card_le_card_of_injOn (fun v : ValidatorIndex => v.toNat) (fun v hv => ?_)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)
    obtain ⟨member, flag⟩ := Finset.mem_filter.mp hv
    rw [Internal.creditedKey] at flag
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (inside v member), of_decide_eq_true flag⟩
  have credited := Internal.credited_keys_le h tailC highC
  have depthEq : (pinTerms config pulled anc fin).depth =
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
  -- The slots of the run's epochs are at most those of the window.
  have near := h.near
  have finalized := UInt64.le_iff_toNat_le.mp h.finalized
  have monotone := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tailC.chainSteps)
  simp only at monotone
  have wide : (getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat + 1 ≤
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := by omega
  have periods := Nat.add_div_le_div_add_div_add_one
    ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)
    (getCurrentEpoch split).toNat (max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
  rw [Nat.sub_add_cancel monotone] at periods
  have periodsLe := Nat.div_le_div_right
    (c := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    (show (getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat ≤
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat by omega)
  have monotoneLe := Nat.div_le_div_right
    (c := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) monotone
  have first := Nat.mul_le_mul_right
    (preset.SLOTS_PER_EPOCH.toNat + (pinTerms config pulled anc fin).depositRecipients) wide
  have second := Nat.mul_le_mul_left preset.SYNC_COMMITTEE_SIZE.toNat
    (show (getCurrentEpoch counted).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
        (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 ≤
      ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) /
        max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2 by omega)
  have bound : ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat + 1) *
      (preset.SLOTS_PER_EPOCH.toNat + (pinTerms config pulled anc fin).depositRecipients) +
        preset.SYNC_COMMITTEE_SIZE.toNat *
          ((getCurrentEpoch counted).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
            (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat +
              1) ≤
      ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) *
          preset.SLOTS_PER_EPOCH.toNat +
        (((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2) *
            preset.SYNC_COMMITTEE_SIZE.toNat +
        ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) *
          (pinTerms config pulled anc fin).depositRecipients :=
    (Nat.add_le_add first second).trans_eq (by ring)
  rw [depthEq]
  omega

/-- The credited keys of the classes and the slashed keys fit the window's credited-key slots. -/
theorem credited_classes_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to C, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ) :
    -- The number of staying keys that C's run credits comes first.
    ((stayingKeys pulled counted V).filter fun v =>
        Internal.creditedKey tailC highC v = true).card +
      -- The credited previous-only keys are added.
      ((previousOnlyKeys counted V).filter fun v =>
        Internal.creditedKey tailC highC v = true).card +
      -- The credited joined keys are added.
      ((joinedKeys pulled counted).filter fun v =>
        Internal.creditedKey tailC highC v = true).card +
      -- The credited newly slashed keys are added.
      ((newlySlashed pulled counted split).filter fun v =>
        Internal.creditedKey tailC highC v = true).card +
      -- The credited created slashed keys are added, and the total is at most the slots below.
      ((createdSlashed counted split).filter fun v =>
        Internal.creditedKey tailC highC v = true).card ≤
    -- The slots are the proposers, the seats and the deposit recipients of the window.
    (pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat +
      ((pinTerms config pulled anc fin).depth /
        max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2) *
          preset.SYNC_COMMITTEE_SIZE.toNat +
      (pinTerms config pulled anc fin).depth *
        (pinTerms config pulled anc fin).depositRecipients := by
  -- A credited created slashed key is a credited key of C's run, in C's registry, like the others.
  classical
  obtain ⟨d45, d46, d56, -, -, -⟩ := Internal.classes_disjoint h
  obtain ⟨dSC, -⟩ := newlySlashed_disjoint h
  obtain ⟨dCS, -⟩ := createdSlashed_disjoint h
  set C4 := (stayingKeys pulled counted V).filter fun v => Internal.creditedKey tailC highC v = true
  set C5 := (previousOnlyKeys counted V).filter fun v => Internal.creditedKey tailC highC v = true
  set C6 := (joinedKeys pulled counted).filter fun v => Internal.creditedKey tailC highC v = true
  set Csc := (newlySlashed pulled counted split).filter fun v =>
    Internal.creditedKey tailC highC v = true
  set Ccs := (createdSlashed counted split).filter fun v =>
    Internal.creditedKey tailC highC v = true
  -- The five classes are apart, and each key of them is in C's registry.
  have apart : Disjoint (C4 ∪ C6) C5 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter_filter d45,
      (Finset.disjoint_filter_filter d56).symm⟩
  have apartSC : Disjoint (C4 ∪ C6 ∪ C5) Csc :=
    Finset.disjoint_of_subset_left (u := stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪
      joinedKeys pulled counted)
      (fun v hv => by
        simp only [C4, C5, C6, Finset.mem_union, Finset.mem_filter] at hv
        simp only [Finset.mem_union]
        tauto)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) dSC)
  have apartCS : Disjoint (C4 ∪ C6 ∪ C5 ∪ Csc) Ccs :=
    Finset.disjoint_of_subset_left (u := stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪
      joinedKeys pulled counted ∪
      newlySlashed pulled counted split)
      (fun v hv => by
        simp only [C4, C5, C6, Csc, Finset.mem_union, Finset.mem_filter] at hv
        simp only [Finset.mem_union]
        tauto)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) dCS)
  have card5 : (C4 ∪ C6 ∪ C5 ∪ Csc ∪ Ccs).card =
      C4.card + C6.card + C5.card + Csc.card + Ccs.card := by
    rw [Finset.card_union_of_disjoint apartCS, Finset.card_union_of_disjoint apartSC,
      Finset.card_union_of_disjoint apart,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter d46)]
  have inCounted : ∀ v ∈ stayingKeys pulled counted V ∪ joinedKeys pulled counted ∪ previousOnlyKeys
    counted V,
      v.toNat < counted.validators.data.size := by
    intro v hv
    simp only [Finset.mem_union] at hv
    rcases hv with (h4 | h6) | h5
    · obtain ⟨w, found, -⟩ :=
        Internal.active_of_activeVoters h.countedIndexable (Finset.mem_filter.mp h4).1
      exact (Array.getElem?_eq_some_iff.mp found).1
    · obtain ⟨w, found, -⟩ :=
        Internal.active_of_activeVoters h.countedIndexable (Finset.mem_filter.mp h6).1
      exact (Array.getElem?_eq_some_iff.mp found).1
    · have listed := (Finset.mem_filter.mp h5).1
      simp only [countedQuorum, quorumVoters, Finset.mem_filter, List.mem_toFinset,
        List.mem_append] at listed
      rcases listed.1 with now | before
      · exact lt_size_of_mem_getActiveValidatorIndices now
      · exact lt_size_of_mem_getActiveValidatorIndices before
  have flagIn : ∀ v : ValidatorIndex, slashedFlagAt counted v.toNat = some true →
      v.toNat < counted.validators.data.size := by
    intro v flag
    simp only [slashedFlagAt, Option.map_eq_some_iff] at flag
    obtain ⟨w, found, -⟩ := flag
    exact (Array.getElem?_eq_some_iff.mp found).1
  have inSC : ∀ v ∈ newlySlashed pulled counted split, v.toNat < counted.validators.data.size :=
    fun v hv => flagIn v (Finset.mem_filter.mp hv).2.1
  have inCS : ∀ v ∈ createdSlashed counted split, v.toNat < counted.validators.data.size :=
    fun v hv => flagIn v (Finset.mem_filter.mp hv).2.2
  have flags : ∀ v ∈ C4 ∪ C6 ∪ C5 ∪ Csc ∪ Ccs, Internal.creditedKey tailC highC v = true := by
    intro v member
    simp only [C4, C5, C6, Csc, Ccs, Finset.mem_union, Finset.mem_filter] at member
    tauto
  have inside : ∀ v ∈ C4 ∪ C6 ∪ C5 ∪ Csc ∪ Ccs, v.toNat < counted.validators.data.size := by
    intro v member
    have classed : v ∈ stayingKeys pulled counted V ∪ joinedKeys pulled counted ∪ previousOnlyKeys
      counted V ∨
        v ∈ newlySlashed pulled counted split ∨ v ∈ createdSlashed counted split := by
      simp only [C4, C5, C6, Csc, Ccs, Finset.mem_union, Finset.mem_filter] at member ⊢
      tauto
    rcases classed with held | held | held
    · exact inCounted v held
    · exact inSC v held
    · exact inCS v held
  have slots := Internal.credited_slots_le h tailC highC _ inside
  rw [Finset.filter_true_of_mem flags, card5] at slots
  omega

/-- The rounding slacks of a set of keys are the upward band for each credited key. -/
theorem band_sum {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high : ℕ) (S : Finset ValidatorIndex) :
    ∑ v ∈ S, Internal.bandC tail high v.toNat =
      preset.upwardBand * (S.filter fun v => Internal.creditedKey tail high v = true).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Internal.bandC Internal.creditedKey
  by_cases credited : 0 < Internal.grossScan v.toNat high tail +
    (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat high tail) +
    Internal.topUpScan tail high v.toNat <;>
    simp [credited]

/-- The credits that a scan reads for a key are at most the credits of its source's events.

The sources of the scan, block and slot, are those that `p` selects. -/
theorem scan_le_events (blockP slotP : BalanceSource → Bool) (p : BalanceSource → Prop)
    [DecidablePred p] (selects : ∀ s, (blockP s = true ∨ slotP s = true) ↔ p s)
    {x y : ForkedBeaconState preset} (tail : Run config checks x y) (high : ℕ)
    (v : ValidatorIndex) {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) :
    (Internal.creditScan blockP slotP v.toNat high tail) ≤
      ((events.filter fun e => p e.source).map (Internal.keyCredit v.toNat)).sum := by
  have scan := Internal.creditScan_sum_le {v} UInt64.toNat blockP slotP high (Internal.keyCredit
    v.toNat) tail
    replayed fun e _ _ => by simp
  simp only [Finset.sum_singleton] at scan
  refine scan.trans (le_of_eq ?_)
  simp only [selects]
  exact Base.sum_map_ite_eq_sum_filter (fun e => p e.source) (Internal.keyCredit v.toNat) events

/-- The credits of a key on C's branch are its proposer credits and deposits, up to consolidations.

The consolidations are those of the replayed events. -/
theorem credit_parts_le {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high : ℕ) (v : ValidatorIndex) {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) :
    Internal.credC tail high v.toNat ≤ Internal.credN tail high v.toNat + Internal.consAmt events
      v.toNat ∧
    Internal.propC tail high v.toNat ≤ Internal.propN tail high v.toNat + Internal.consAmt events
      v.toNat := by
  have cons := Internal.scan_le_events (fun s => decide (s = .consolidations))
    (fun s => decide (s = .consolidations)) (· = .consolidations) (by intro s; simp) tail high v
    replayed
  have c := Internal.credC_split tail high v.toNat
  have p := Internal.propC_split tail high v.toNat
  exact ⟨by unfold Internal.consAmt; omega, by unfold Internal.consAmt; omega⟩

/-- C's proposer credits to inactive counted keys outside the voter set count at weight three. -/
theorem budget_exitingCredits
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run reaches a state `b` from the genesis state `g`.
    {b : BeaconState preset fork} (toB : Run config checks g ⟨fork, b⟩)
    -- The state `b` is reached from `fin`, or it precedes `fin` in the same epoch.
    (link : Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, b⟩) ∨
      ∃ _ : Run config checks ⟨fork, b⟩ ⟨fork, fin⟩, getCurrentEpoch fin = getCurrentEpoch b)
    -- This run starts at the split's epoch, so its credits are proposer credits only.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The split is in the epoch of `b`, so no consolidation or deposit credit falls inside `pre`.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- C's run goes from the split to C, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    {eventsC : List (BalanceEvent preset)}
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    (replayedC : tailC.balanceEvents highC = .ok eventsC) :
    -- Ten covers the rounded exit charge and a compounding of a tenth of the keys' total.
    10 *
      -- Twice the previous-only keys' credits on `pre` and on C's run come first.
      (2 * ((∑ v ∈ (previousOnlyKeys counted V), Internal.propN pre highC v.toNat) +
        ∑ v ∈ (previousOnlyKeys counted V), Internal.propC tailC highC v.toNat)) +
      -- The reserve also accounts separately for two more bands per credited key in this group.
      2 * ((∑ v ∈ (previousOnlyKeys counted V), Internal.propN pre highC v.toNat) +
        ∑ v ∈ (previousOnlyKeys counted V), Internal.propN tailC highC v.toNat) +
        -- The reserve accounts separately for the proposer's sync rewards.
        22 * ((pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).syncProposer) ≤
      10 * (pinTerms config pulled anc fin).exitingCredits +
        -- The bound adds the amounts transferred by consolidation.
        20 * (∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat) := by
  -- The proposer credits fit the pin's per-epoch bound, and their consolidation part is `consAmt`.
  have rewards := Internal.proposer_rewards_le h toB link pre sameEpoch tailC highC
      (previousOnlyKeys
    counted V)
  simp only [Internal.propN_append, Finset.sum_add_distrib] at rewards
  have parts : ∑ v ∈ (previousOnlyKeys counted V), Internal.propC tailC highC v.toNat ≤
      ∑ v ∈ (previousOnlyKeys counted V), Internal.propN tailC highC v.toNat +
        ∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => (Internal.credit_parts_le tailC highC v replayedC).2
  have exiting : (pinTerms config pulled anc fin).exitingCredits =
      (22 * ((pinTerms config pulled anc fin).depth *
        (pinTerms config pulled anc fin).proposerCredit) + 9) / 10 := rfl
  rw [exiting]
  omega

/-- The credit budget includes proposer rewards, a deposit flow and credited keys. -/
private theorem credits_budget (config : Config) (pulled anc fin : BeaconState preset fork) :
    -- Some deposit flow, whistleblower extra `wb` and credited-key count `ck` meet the facts below.
    ∃ flow wb ck : ℕ,
      -- From Electra, the separate deposit queue budget counts that flow at weight three.
      (.pectra ≤ fork → (pinTerms config pulled anc fin).queueDep = 3 * flow) ∧
      -- Before Electra, the flow is one cap for each deposit that the window's blocks can hold.
      (fork < .pectra → flow = (pinTerms config pulled anc fin).depthFin *
        preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat *
          preset.MAX_EFFECTIVE_BALANCE.toNat) ∧
      -- Credits are 11/10 of proposer rewards, flow and `wb`, rounded up, plus `ck` upward bands.
      (pinTerms config pulled anc fin).credits =
        (11 * ((pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).proposerCredit + flow + wb) + 9) / 10 +
          ck * preset.upwardBand ∧
      -- The count `ck` is at least the proposers, seats and deposit recipients of the window.
      (pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat +
        ((pinTerms config pulled anc fin).depth /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2) *
            preset.SYNC_COMMITTEE_SIZE.toNat +
        (pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).depositRecipients ≤ ck := by
  dsimp only [pinTerms]
  refine ⟨_, _, _, fun electra => ?_, fun before => ?_, rfl, Nat.le_add_right _ _⟩
  · simp only [electra, ↓reduceIte, ↓reduceDIte]
    omega
  · have nle : ¬ (.pectra ≤ fork) := Nat.not_le_of_lt before
    simp only [nle, ↓reduceIte]

/-- The deposits of the classes fit the credit budget's deposit flow. -/
private theorem deposits_union_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The horizon of C's run.
    (highC : ℕ)
    -- C is at an epoch of at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- C's run records `eventsC` up to `highC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The deposit flow of the credit budget.
    (flow : ℕ)
    -- From Electra, the deposit queue budget is three times the flow.
    (queue : .pectra ≤ fork → (pinTerms config pulled anc fin).queueDep = 3 * flow)
    -- Before Electra, the flow is one cap for each deposit that the window's blocks can hold.
    (window : fork < .pectra → flow = (pinTerms config pulled anc fin).depthFin *
      preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat *
        preset.MAX_EFFECTIVE_BALANCE.toNat) :
    -- Take the deposit credits and top-ups of the staying and joined keys on C's run.
    (∑ v ∈ stayingKeys pulled counted V ∪ joinedKeys pulled counted,
        ((Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC
          tailC) + Internal.topUpC tailC highC v.toNat)) +
      -- With the counted deposits of the newly and created slashed keys, they are at most the flow.
      (∑ v ∈ newlySlashed pulled counted split ∪ createdSlashed counted split,
        Internal.depPreAt tailC highC eventsC v.toNat) ≤ flow := by
  classical
  have quorum : stayingKeys pulled counted V ∪ joinedKeys pulled counted ⊆
      stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled counted := fun v
        member => by
    simp only [Finset.mem_union] at member ⊢
    tauto
  -- The classes of C's quorum are apart from the slashed keys, and the deposits fit the flow.
  have apart : Disjoint (stayingKeys pulled counted V ∪ joinedKeys pulled counted)
      (newlySlashed pulled counted split ∪ createdSlashed counted split) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left quorum (newlySlashed_disjoint h).1,
      Finset.disjoint_of_subset_left (fun v m => Finset.mem_union_left _ (quorum m))
        (createdSlashed_disjoint h).1⟩
  -- Before Electra, every class counts its cut block deposits.
  by_cases electra : .pectra ≤ fork
  swap
  · -- Before Electra no epoch pass credits a deposit, and the slashed keys read their cut ones.
    have before : fork < .pectra := Nat.lt_of_not_le electra
    obtain ⟨toFin⟩ := h.toFin
    obtain ⟨fromFin⟩ := h.fromFin
    have zero (v : ValidatorIndex) := Internal.slotDeposit_zero_pre h.genesis
      (toFin.append fromFin) tailC before (Internal.Setting.delay h) v.toNat highC
    simp only [zero, Nat.zero_add, Internal.depPreAt_pre tailC before]
    rw [← Finset.sum_union apart, window before]
    -- The cut block deposits fit one cap for each deposit of each slot of the run's epochs.
    have slots := h.twoSlots
    have fits := Internal.topUpC_sum_le_window_pre tailC before highC
      ((stayingKeys pulled counted V ∪ joinedKeys pulled counted) ∪
        (newlySlashed pulled counted split ∪ createdSlashed counted split)) (by omega)
    have near := h.near
    have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
    have depthFin : (pinTerms config pulled anc fin).depthFin =
        (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
    simp only at fits finSplit
    refine fits.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ ?_)))
    omega
  -- From Electra no block deposit credits a key, and the deposits fit the queue at weight three.
  have zero (v : ValidatorIndex) := Internal.topUpC_of_electra tailC electra highC v.toNat
  simp only [zero, Nat.add_zero, Internal.depPreAt_of_electra tailC electra]
  -- A key slashed at C counts the deposits of the events that do not hold it slashed.
  have queued := Internal.deposits_active_le h electra tailC highC endEpochC replayedC _ _ apart
      (fun v member => ?_) fun v member => ?_
  · rw [queue electra] at queued
    omega
  · have countedActive : v ∈ countedActiveVoters counted := by
      rcases Finset.mem_union.mp member with m | m
      · exact (Finset.mem_filter.mp m).1
      · exact (Finset.mem_filter.mp m).1
    obtain ⟨w, found, active⟩ := Internal.active_of_activeVoters h.countedIndexable countedActive
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact ⟨w, found, active.2⟩
  · have flag : slashedFlagAt counted v.toNat = some true := by
      rcases Finset.mem_union.mp member with m | m
      · exact (Finset.mem_filter.mp m).2.1
      · exact (Finset.mem_filter.mp m).2.2
    simpa [slashedFlagAt, Option.map_eq_some_iff] using flag

/-- The credits bound, from the proposer rewards, the deposits and the classes' credited keys. -/
private theorem budget_credits_of
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The run `pre` goes from a state `b` to the split.
    {b : BeaconState preset fork} (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- C's run goes from the split to C, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    {eventsC : List (BalanceEvent preset)}
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The proposer budget covers the five classes' proposer rewards and the sync proposer share.
    (rewards : (∑ v ∈ stayingKeys pulled counted V, Internal.propN tailC highC v.toNat) +
      (∑ v ∈ previousOnlyKeys counted V, Internal.propN pre highC v.toNat) +
      (∑ v ∈ previousOnlyKeys counted V, Internal.propN tailC highC v.toNat) +
      (∑ v ∈ joinedKeys pulled counted, Internal.propN tailC highC v.toNat) +
      (∑ v ∈ newlySlashed pulled counted split, Internal.propN pre highC v.toNat) +
      (∑ v ∈ newlySlashed pulled counted split, Internal.propN tailC highC v.toNat) +
      (∑ v ∈ createdSlashed counted split, Internal.propN tailC highC v.toNat) +
      (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).syncProposer ≤
      (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).proposerCredit)
    -- The credit budget reads a deposit flow, a whistleblower allowance and credited-key slots.
    (flow wb ck : ℕ)
    -- The pin's credits term is the sum below.
    (credits : (pinTerms config pulled anc fin).credits =
      -- Eleven tenths of the window's proposer credit, `flow` and `wb`, rounded up, come first.
      (11 * ((pinTerms config pulled anc fin).depth *
        (pinTerms config pulled anc fin).proposerCredit + flow + wb) + 9) / 10 +
        -- Then `ck` upward bands are added.
        ck * preset.upwardBand)
    -- The deposits of the staying and joined keys, with those of the slashed keys, fit `flow`.
    (deposits : (∑ v ∈ stayingKeys pulled counted V ∪ joinedKeys pulled counted,
        ((Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC
          tailC) + Internal.topUpC tailC highC v.toNat)) +
      -- The deposits of a key slashed at C count only those that can raise it before its slashing.
      (∑ v ∈ newlySlashed pulled counted split ∪ createdSlashed counted split,
        Internal.depPreAt tailC highC eventsC v.toNat) ≤ flow)
    -- This compares the credited keys of the classes with the credited-key slots.
    (cards :
      ((stayingKeys pulled counted V).filter fun v =>
        Internal.creditedKey tailC highC v = true).card +
      ((previousOnlyKeys counted V).filter fun v =>
        Internal.creditedKey tailC highC v = true).card +
      ((joinedKeys pulled counted).filter fun v =>
        Internal.creditedKey tailC highC v = true).card +
      ((newlySlashed pulled counted split).filter fun v =>
        Internal.creditedKey tailC highC v = true).card +
      ((createdSlashed counted split).filter fun v =>
        Internal.creditedKey tailC highC v = true).card ≤ ck) :
    -- Ten times the classes' credits, their bands and the slashed keys' shares come first.
    10 * ((∑ v ∈ (stayingKeys pulled counted V), Internal.credC tailC highC v.toNat) +
      (∑ v ∈ (joinedKeys pulled counted), Internal.credC tailC highC v.toNat) +
      (∑ v ∈ (previousOnlyKeys counted V), Internal.propN pre highC v.toNat) +
      (∑ v ∈ (previousOnlyKeys counted V), Internal.propC tailC highC v.toNat) +
      (∑ v ∈ (stayingKeys pulled counted V), Internal.bandC tailC highC v.toNat) +
      (∑ v ∈ (previousOnlyKeys counted V), Internal.bandC tailC highC v.toNat) +
      (∑ v ∈ (joinedKeys pulled counted), Internal.bandC tailC highC v.toNat) +
      Internal.wShare preset fork ((∑ v ∈ newlySlashed pulled counted split, Internal.propN tailC
        highC v.toNat) +
        ∑ v ∈ newlySlashed pulled counted split, Internal.depPreAt tailC highC eventsC v.toNat) +
      Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.propN pre highC
        v.toNat) +
      (∑ v ∈ newlySlashed pulled counted split, Internal.bandC tailC highC v.toNat) +
      Internal.wShare preset fork ((∑ v ∈ createdSlashed counted split, Internal.propN tailC highC
        v.toNat) +
        ∑ v ∈ createdSlashed counted split, Internal.depPreAt tailC highC eventsC v.toNat) +
      (∑ v ∈ createdSlashed counted split, Internal.bandC tailC highC v.toNat)) +
      -- The credits without consolidations are added once more, for their compounding.
      ((∑ v ∈ (stayingKeys pulled counted V), Internal.credN tailC highC v.toNat) +
        (∑ v ∈ (joinedKeys pulled counted), Internal.credN tailC highC v.toNat) +
        (∑ v ∈ (previousOnlyKeys counted V), Internal.propN pre highC v.toNat) +
        (∑ v ∈ (previousOnlyKeys counted V), Internal.propN tailC highC v.toNat)) +
        -- Eleven times the window's sync part of the proposer credit is added.
        11 * ((pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).syncProposer) ≤
      -- The bound is ten times the pin's credits term, plus the next sum.
      10 * (pinTerms config pulled anc fin).credits +
        -- It is ten times the consolidation credits of the staying, joined and previous-only keys.
        10 * ((∑ v ∈ (stayingKeys pulled counted V), Internal.consAmt eventsC v.toNat) +
          (∑ v ∈ (joinedKeys pulled counted), Internal.consAmt eventsC v.toNat) +
          (∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat)) := by
  -- The reserve charges consolidation transfers and sync rewards separately.
  classical
  obtain ⟨-, d46, -, -, -, -⟩ := Internal.classes_disjoint h
  have dSCCS : Disjoint (newlySlashed pulled counted split) (createdSlashed counted split) :=
    Finset.disjoint_of_subset_left Finset.subset_union_right (createdSlashed_disjoint h).1
  have parts (S : Finset ValidatorIndex) := fun v (_ : v ∈ S) => Internal.credit_parts_le tailC
    highC v
    replayedC
  have sumLe (S : Finset ValidatorIndex) (f g : ValidatorIndex → ℕ)
      (le : ∀ v ∈ S, f v ≤ g v) : ∑ v ∈ S, f v ≤ ∑ v ∈ S, g v := Finset.sum_le_sum le
  have c4 := sumLe (stayingKeys pulled counted V) _ (fun v => Internal.credN tailC highC v.toNat +
    Internal.consAmt eventsC v.toNat) fun v m => (parts _ v m).1
  have c6 := sumLe (joinedKeys pulled counted) _ (fun v => Internal.credN tailC highC v.toNat +
    Internal.consAmt eventsC v.toNat) fun v m => (parts _ v m).1
  have c5 := sumLe (previousOnlyKeys counted V) _ (fun v => Internal.propN tailC highC v.toNat +
    Internal.consAmt eventsC v.toNat) fun v m => (parts _ v m).2
  simp only [Finset.sum_add_distrib] at c4 c6 c5
  have e4 : ∑ v ∈ stayingKeys pulled counted V, Internal.credN tailC highC v.toNat =
      (∑ v ∈ stayingKeys pulled counted V, Internal.propN tailC highC v.toNat) + ∑ v ∈ stayingKeys
        pulled counted V,
        ((Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC
          tailC) + Internal.topUpC tailC highC v.toNat) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      rw [Internal.credN_split, Nat.add_assoc]
  have e6 : ∑ v ∈ joinedKeys pulled counted, Internal.credN tailC highC v.toNat =
      (∑ v ∈ joinedKeys pulled counted, Internal.propN tailC highC v.toNat) + ∑ v ∈ joinedKeys
        pulled counted,
        ((Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC
          tailC) + Internal.topUpC tailC highC v.toNat) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      rw [Internal.credN_split, Nat.add_assoc]
  rw [Finset.sum_union d46, Finset.sum_union dSCCS] at deposits
  have w1 := Internal.wShare_le (fork := fork) h.facts ((∑ v ∈ newlySlashed pulled counted split,
    Internal.propN tailC highC v.toNat) + ∑ v ∈ newlySlashed pulled counted split,
      Internal.depPreAt tailC highC eventsC v.toNat)
  have w3 := Internal.wShare_le (fork := fork) h.facts (∑ v ∈ newlySlashed pulled counted split,
    Internal.propN pre highC v.toNat)
  have w2 := Internal.wShare_le (fork := fork) h.facts ((∑ v ∈ createdSlashed counted split,
    Internal.propN tailC highC v.toNat) + ∑ v ∈ createdSlashed counted split,
      Internal.depPreAt tailC highC eventsC v.toNat)
  have bands : (∑ v ∈ stayingKeys pulled counted V, Internal.bandC tailC highC v.toNat) +
      (∑ v ∈ previousOnlyKeys counted V, Internal.bandC tailC highC v.toNat) +
      (∑ v ∈ joinedKeys pulled counted, Internal.bandC tailC highC v.toNat) +
      (∑ v ∈ newlySlashed pulled counted split, Internal.bandC tailC highC v.toNat) +
      (∑ v ∈ createdSlashed counted split, Internal.bandC tailC highC v.toNat) ≤ ck *
          preset.upwardBand
        := by
    simp only [Internal.band_sum, ← Nat.mul_add]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ cards
  omega

/-- C's non-attestation credits to keys counted once. -/
theorem budget_credits
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run reaches a state `b` from the genesis state `g`.
    {b : BeaconState preset fork} (toB : Run config checks g ⟨fork, b⟩)
    -- The state `b` is reached from `fin`, or it precedes `fin` in the same epoch.
    (link : Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, b⟩) ∨
      ∃ _ : Run config checks ⟨fork, b⟩ ⟨fork, fin⟩, getCurrentEpoch fin = getCurrentEpoch b)
    -- A previous-only key also reads the proposer credits of the run `pre` from `b` to the split.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The split is in the epoch of `b`, so `pre` leads to the split from within its epoch.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- C's run goes from the split to C, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of C is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    {eventsC : List (BalanceEvent preset)}
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    (replayedC : tailC.balanceEvents highC = .ok eventsC) :
    -- Ten covers the rounded credit charge and a compounding of a tenth of the keys' total.
    10 *
      -- The classes' credits, their bands and the slashed keys' shares come first.
      ((∑ v ∈ (stayingKeys pulled counted V), Internal.credC tailC highC v.toNat) +
      (∑ v ∈ (joinedKeys pulled counted), Internal.credC tailC highC v.toNat) +
      (∑ v ∈ (previousOnlyKeys counted V), Internal.propN pre highC v.toNat) +
      (∑ v ∈ (previousOnlyKeys counted V), Internal.propC tailC highC v.toNat) +
      -- Each credited staying, previous-only or joined key uses one rounding band.
      (∑ v ∈ (stayingKeys pulled counted V), Internal.bandC tailC highC v.toNat) +
      (∑ v ∈ (previousOnlyKeys counted V), Internal.bandC tailC highC v.toNat) +
      (∑ v ∈ (joinedKeys pulled counted), Internal.bandC tailC highC v.toNat) +
      -- The whistleblower shares and bands of the newly slashed and created slashed keys are added.
      Internal.wShare preset fork ((∑ v ∈ newlySlashed pulled counted split, Internal.propN tailC
        highC v.toNat) +
        ∑ v ∈ newlySlashed pulled counted split, Internal.depPreAt tailC highC eventsC v.toNat) +
      Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.propN pre highC
        v.toNat) +
      (∑ v ∈ newlySlashed pulled counted split, Internal.bandC tailC highC v.toNat) +
      Internal.wShare preset fork ((∑ v ∈ createdSlashed counted split, Internal.propN tailC highC
        v.toNat) +
        ∑ v ∈ createdSlashed counted split, Internal.depPreAt tailC highC eventsC v.toNat) +
      (∑ v ∈ createdSlashed counted split, Internal.bandC tailC highC v.toNat)) +
      -- The credits without consolidations are added once more, for their compounding.
      ((∑ v ∈ (stayingKeys pulled counted V), Internal.credN tailC highC v.toNat) +
        (∑ v ∈ (joinedKeys pulled counted), Internal.credN tailC highC v.toNat) +
        (∑ v ∈ (previousOnlyKeys counted V), Internal.propN pre highC v.toNat) +
        (∑ v ∈ (previousOnlyKeys counted V), Internal.propN tailC highC v.toNat)) +
        -- Eleven times the window's sync part of the proposer credit is added.
        11 * ((pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).syncProposer) ≤
      -- The bound is ten times the pin's credits term, plus the next sum.
      10 * (pinTerms config pulled anc fin).credits +
        -- It is ten times the consolidation credits of the staying, joined and previous-only keys.
        10 * ((∑ v ∈ (stayingKeys pulled counted V), Internal.consAmt eventsC v.toNat) +
          (∑ v ∈ (joinedKeys pulled counted), Internal.consAmt eventsC v.toNat) +
          (∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat)) := by
  -- The reserve charges consolidation transfers and the proposer's sync rewards separately.
  obtain ⟨flow, wb, ck, queue, window, credits, slots⟩ := credits_budget config pulled anc fin
  exact budget_credits_of h pre tailC highC replayedC
    (by
      obtain ⟨d45, d46, d56, -, -, -⟩ := Internal.classes_disjoint h
      have := Internal.proposer_rewards_le h toB link pre sameEpoch tailC highC
        (stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪
        joinedKeys pulled counted ∪ newlySlashed pulled counted split ∪ createdSlashed counted
            split)
      simp only [Internal.propN_append, Finset.sum_add_distrib] at this
      simp only [Finset.sum_union (createdSlashed_disjoint h).1, Finset.sum_union
          (newlySlashed_disjoint
        h).1,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨d46, d56⟩),
        Finset.sum_union d45] at this
      omega)
    flow wb ck credits (deposits_union_le h tailC highC endEpochC replayedC flow queue window)
    ((Internal.credited_classes_le h tailC highC).trans slots)

/-- The previous-only keys are at most the keys that R reads as exiting and the queue keys.

A previous-only key is read as exiting at R, or has a departure charge on C's run. -/
theorem card_previousOnlyKeys_le (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) :
    (previousOnlyKeys counted V).card ≤ ((pinTerms config pulled anc fin).positions.filter fun i =>
        (pinTerms config pulled anc fin).exitingB i = true).card +
      (pinTerms config pulled anc fin).queueKeys := by
  classical
  set A := (previousOnlyKeys counted V).filter fun v =>
    (pinTerms config pulled anc fin).exitingB v.toNat = true
  set B := (previousOnlyKeys counted V).filter fun v => ∃ c ∈ tailC.departureCharges, c.index =
      v.toNat
  have cover : previousOnlyKeys counted V ⊆ A ∪ B := by
    intro v inK5
    by_cases exiting : (pinTerms config pulled anc fin).exitingB v.toNat = true
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inK5, exiting⟩)
    · have flag : (pinTerms config pulled anc fin).exitingB v.toNat = false := by
        simpa using exiting
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨inK5, previousOnlyKeys_charged h tailC inK5 flag⟩)
  have exitingLe := Internal.card_exitingB_le config pulled anc fin A fun v hv =>
    (Finset.mem_filter.mp hv).2
  have chargedLe := charged_count h tailC
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add exitingLe chargedLe))

/-- The events of the sources of consolidations and deposits are at most those of each source. -/
private theorem sum_filter_cons_dep_le (events : List (BalanceEvent preset))
    (f : BalanceEvent preset → ℕ) :
    ((events.filter fun e => decide (e.source = .consolidations ∨ e.source = .deposits)).map
        f).sum ≤
      ((events.filter fun e => decide (e.source = .deposits)).map f).sum +
        ((events.filter fun e => decide (e.source = .consolidations)).map f).sum := by
  have same : (fun e : BalanceEvent preset =>
      decide (e.source = .consolidations ∨ e.source = .deposits)) =
        fun e => decide (e.source = .deposits) || decide (e.source = .consolidations) := by
    funext e
    cases e.source <;> decide
  rw [same]
  have apart : ∀ s : BalanceSource, ¬ (decide (s = .deposits) = true ∧
      decide (s = .consolidations) = true) := fun s h => by
    simp at h
    exact absurd (h.1.symm.trans h.2) (by decide)
  exact (Internal.sum_filter_or events (fun e => decide (e.source = .deposits))
    (fun e => decide (e.source = .consolidations)) (fun e => apart e.source) f).le

/-- A slot step raises the balance of a key that is idle in the previous epoch by its credits. -/
private theorem slot_idle_step {g m n : ForkedBeaconState preset}
    -- A run reaches `m` from the state `g`.
    (shared : Run config checks g m)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- Processing one slot takes `m` to `n`.
    (ok : advanceSlotAcross config checks m = .ok n)
    -- The state `m` is at or after Altair.
    (altair : .altair ≤ m.fork) (beforePq : n.fork < .pq)
    -- A key at position `v`.
    (v : ℕ)
    -- The key `v` is in the registry of `m`, or the balances of `m` match its registry.
    (known : v < m.state.validators.data.size ∨ BalancesMatch m.state)
    -- The key `v` is not active in the previous epoch of `m`.
    (idle : v.toUInt64 ∉ getActiveValidatorIndices m.state (getPreviousEpoch m.state)) :
    -- The balance of `v` rises by at most its deposit and consolidation credits in the slot.
    actualBalanceAt n v ≤ actualBalanceAt m v +
      Internal.stepCredit (fun _ => false) (fun s => decide (s = .deposits)) v
        (Step.slot ok : Step config checks m n) +
      Internal.stepCredit (fun _ => false) (fun s => decide (s = .consolidations)) v
        (Step.slot ok : Step config checks m n) := by
  -- The epoch rewards of such a key are 0, and the slot has no sync events.
  obtain ⟨events, replayed⟩ := (Step.slot ok : Step config checks m n).balanceEvents_ok_any_fork
  have base := Internal.step_balance_le (Step.slot ok : Step config checks m n) v
  have rewards := Internal.epochRewards_le (Step.slot ok : Step config checks m n) altair
    (shared.invariant genesis.invariant).registryIndexable v
    known 0 0 (.inl idle) (.inl idle)
  have rewardsZero : Internal.epochRewards v (Step.slot ok : Step config checks m n) = 0 := by
    simpa using rewards
  have sources := Internal.step_credit_le_sources shared genesis (Step.slot ok : Step config checks
    m n) (.of_lt_pq beforePq)
    v replayed
  have syncZero := (Internal.slot_syncDebit_zero ok replayed v).2
  have split := sum_filter_cons_dep_le events (Internal.keyCredit v)
  simp only [Internal.stepCredit, Internal.stepNet, replayed, Except.toOption, Option.getD_some,
    syncZero] at base sources ⊢
  simp only [List.filter_false, List.map_nil, List.sum_nil] at sources
  omega

/-- A block step gives no gross credit to a key that is not active and holds no seat. -/
private theorem block_idle_step {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The RANDAO mixes span more than `MIN_SEED_LOOKAHEAD + 2` epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The largest seed lookahead is at least the smallest plus one.
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A fork `f`, the states `s` and `t`, and an execution engine.
    {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    -- A signed block.
    {signed : SignedBeaconBlock preset f}
    -- No fork upgrade is due at the slot of `s`.
    {due : upgradeDue config ⟨f, s⟩ = false}
    -- Applying the signed block to `s` gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- A run reaches `s` from `g`.
    (shared : Run config checks g ⟨f, s⟩)
    -- The fork is Altair or later.
    (altair : .altair ≤ f) (beforePq : f < .pq)
    -- A key at position `v`.
    (v : ℕ)
    -- The key `v` is not active at the epoch of `s`.
    (notActive : ∀ w, s.validators.data[v]? = some w →
      isActiveValidator w (getCurrentEpoch s) = false)
    -- In `t`, the activation epoch of `v` is the far future or after the epoch following `t`'s.
    (notSeated : ∀ w, t.validators.data[v]? = some w → w.activationEpoch = FAR_FUTURE_EPOCH ∨
      (getCurrentEpoch t).toNat + 1 < w.activationEpoch.toNat) :
    -- The block step credits `v` nothing from rewards, slashings or sync events.
    Internal.stepCredit (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ =>
      false) v
      (Step.block engine signed due ok) = 0 := by
  -- A key that is not active at the epoch of the step is not its proposer.
  obtain ⟨K, -, proposer, keys⟩ := Internal.block_step_gross_keys genesis apart shared altair
    (engine := engine) (signed := signed) (due := due) (ok := ok)
  by_contra nonzero
  rcases keys v (Nat.pos_of_ne_zero nonzero) with member | ⟨altair, w, found, seat⟩
  · obtain ⟨p, read, same⟩ := proposer v member
    have active := (Run.lookaheadActive covers genesis shared
      beforePq).proposer_active read
    rw [same] at active
    obtain ⟨w, found, isActive⟩ := isActiveAt_eq_true_iff.mp active
    rw [notActive w found] at isActive
    exact Bool.false_ne_true isActive
  -- A key whose activation is too late for a committee to sample it holds no seat.
  · have run := shared.snoc (Step.block engine signed due ok)
    obtain ⟨j, w', found', keyed, assigned, late⟩ :=
      (run.syncCommittee_activation_bounded genesis altair).1 w.pubkey seat
    obtain rfl := (run.pubkeysDistinct genesis beforePq).index_eq found
      found' keyed.symm
    obtain rfl := Option.some.inj (found.symm.trans found')
    rcases notSeated w found with far | later
    · exact assigned far
    · have bound : w.activationEpoch.toNat ≤ (getCurrentEpoch t).toNat + 1 := late
      omega

/-- A key that is idle along a prefix of C's run has a balance at most its credits there. -/
private theorem key_idle_walk
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The key `v` fits a 64-bit index.
    {z : ForkedBeaconState preset} (v : ℕ) (small : v < 2 ^ 64) (highC : ℕ)
    -- The epoch of `z` is at most `highC + 1`.
    (zHigh : (getCurrentEpoch z.state).toNat ≤ highC + 1) (zPq : z.fork < .pq)
    -- At each state with a run to `z`, an assigned activation of the key is past the next epoch.
    (ahead : ∀ m : ForkedBeaconState preset, Run config checks m z → ∀ w : Validator,
      m.state.validators.data[v]? = some w → w.activationEpoch ≠ FAR_FUTURE_EPOCH →
        (getCurrentEpoch m.state).toNat + 1 < w.activationEpoch.toNat)
    -- The balance of the key at the split is zero.
    (start : actualBalanceAt (⟨fork, split⟩ : ForkedBeaconState preset) v = 0) :
    -- Take a run `pre` from the split to a state `m` that has a run to `z`.
    ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨fork, split⟩ m),
      -- No block step gives it a gross credit, since it is neither a proposer nor on a seat.
      Run config checks m z → Internal.grossScan v highC pre = 0 ∧ actualBalanceAt m v ≤
        -- A slot step credits it the credits of deposits and consolidations, since it is idle.
        (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v highC pre) +
        (Internal.creditScan (fun _ => false) (fun s => decide (s = .consolidations)) v highC pre) +
        -- Before Electra, a block step credits it its block deposits.
        Internal.topUpScan pre highC v := by
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  -- The key is not active at any epoch up to the current one, at a state of the rest of the run.
  have inactive : ∀ m : ForkedBeaconState preset, Run config checks m z → ∀ w : Validator,
      m.state.validators.data[v]? = some w → ∀ e : Epoch,
        e.toNat ≤ (getCurrentEpoch m.state).toNat → isActiveValidator w e = false := by
    intro m run w found e le
    by_contra active
    simp only [Bool.not_eq_false] at active
    have lowEpoch := UInt64.le_iff_toNat_le.mp (activationLe_of_active active)
    have := ahead m run w found (Consensus.Internal.assigned_of_active active)
    omega
  intro m pre
  induction pre with
  | nil =>
    intro _
    rw [start]
    exact ⟨rfl, Nat.zero_le _⟩
  | @snoc middle last pre step ih =>
    intro post
    have shared : Run config checks g middle := (toFin.append fromFin).append pre
    have afterStep : Run config checks middle z := (Run.nil.snoc step).append post
    have middleZ := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps afterStep.chainSteps)
    have lastFork := fork_le_of_chainSteps post.chainSteps
    have lastPq : last.fork < .pq := Nat.lt_of_le_of_lt lastFork zPq
    have selected : (getCurrentEpoch middle.state).toNat ≤ highC + 1 := by omega
    rw [Internal.grossScan_snoc, Internal.creditScan_snoc, Internal.creditScan_snoc]
    unfold Internal.topUpScan at ih ⊢
    rw [Internal.creditScan_snoc]
    simp only [selected, ↓reduceIte]
    obtain ⟨noGross, before⟩ := ih afterStep
    cases step with
    | block engine signed due ok =>
      have gross := Internal.block_balance_le_gross (engine := engine) (signed := signed) (due :=
        due)
        (ok := ok) shared h.genesis v
      have zero := block_idle_step (engine := engine) (signed := signed) (due := due) (ok := ok)
        h.genesis h.parameters.lookahead h.facts.covers shared
        (Nat.le_trans h.altair (fork_le_of_chainSteps pre.chainSteps))
        lastPq v
        (fun w found => inactive _ afterStep w found _ (Nat.le_refl _))
        (fun w found => by
          by_cases assigned : w.activationEpoch = FAR_FUTURE_EPOCH
          · exact .inl assigned
          · exact .inr (ahead _ post w found assigned))
      exact ⟨by omega, by omega⟩
    | slot ok =>
      have middleAltair : .altair ≤ middle.fork :=
        Nat.le_trans h.altair (fork_le_of_chainSteps pre.chainSteps)
      have known : v < middle.state.validators.data.size ∨ BalancesMatch middle.state := by
        by_cases inside : v < middle.state.validators.data.size
        · exact .inl inside
        · exact .inr (Run.invariant (Genesis.invariant h.genesis) shared).balancesMatch
      have idle : v.toUInt64 ∉ getActiveValidatorIndices middle.state
          (getPreviousEpoch middle.state) := by
        intro active
        obtain ⟨w, found, isActive⟩ :=
          (mem_getActiveValidatorIndices_of_indexable
            (Run.invariant (Genesis.invariant h.genesis) shared).registryIndexable).mp active
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small] at found
        have previous := getPreviousEpoch_toNat middle.state
        rw [inactive middle afterStep w found _ (by omega)] at isActive
        exact Bool.false_ne_true isActive
      have noCredit : Internal.stepCredit (fun s => decide (s = .rewards ∨ s = .slashings ∨ s =
        .sync))
          (fun _ => false) v (Step.slot ok : Step config checks middle last) = 0 := by
        simp [Internal.stepCredit]
      have step := slot_idle_step shared h.genesis ok middleAltair
        lastPq v known idle
      exact ⟨by omega, by omega⟩

/-- A voter that is active at a state has its activation assigned and reached. -/
theorem activated_of_activeVoters {s : BeaconState preset fork}
    (indexable : s.RegistryIndexable) {v : ValidatorIndex} (member : v ∈ activeVoters s) :
    ∃ w, s.validators.data[v.toNat]? = some w ∧ w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
      w.activationEpoch ≤ getCurrentEpoch s := by
  obtain ⟨w, found, active⟩ := Internal.active_of_activeVoters indexable member
  exact ⟨w, found, Consensus.Internal.assigned_of_active active, activationLe_of_active active⟩

/-- A voter of the quorum has its activation assigned and reached.

The quorum holds the keys that are active at the current or the previous epoch. -/
theorem activated_of_quorum {s : BeaconState preset fork} (indexable : s.RegistryIndexable)
    {v : ValidatorIndex} (member : v ∈ countedQuorum s) :
    ∃ w, s.validators.data[v.toNat]? = some w ∧ w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
      w.activationEpoch ≤ getCurrentEpoch s := by
  have listed := (Finset.mem_filter.mp (member : v ∈ quorumVoters s)).1
  rw [List.mem_toFinset, List.mem_append] at listed
  rcases listed with now | before
  · exact Internal.activated_of_activeVoters indexable (by simpa [activeVoters] using now)
  · obtain ⟨w, found, active⟩ := (mem_getActiveValidatorIndices_of_indexable indexable).mp before
    exact ⟨w, found, Consensus.Internal.assigned_of_active active,
      UInt64.le_trans (activationLe_of_active active) (getPreviousEpoch_le s)⟩

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key that C activates has its activation before its exit. -/
private theorem activated_ordered (h : Setting config checks g split fin pulled anc counted V)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {v : ValidatorIndex}
    (activated : ∃ w, counted.validators.data[v.toNat]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ w.activationEpoch ≤ getCurrentEpoch counted) :
    ∀ vy, counted.validators.data[v.toNat]? = some vy →
      vy.activationEpoch.toNat < vy.exitEpoch.toNat := by
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨w, foundC, neFar, -⟩ := activated
  intro vy found
  obtain rfl := Option.some.inj (found.symm.trans foundC)
  have farToNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have bound := vy.activationEpoch.toNat_lt
  have notFar : vy.activationEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
    neFar (UInt64.toNat_inj.mp (by rw [same]; rfl))
  by_cases exit : vy.exitEpoch = FAR_FUTURE_EPOCH
  · rw [exit]
    omega
  · have gap := (toFin.append (fromFin.append tailC)).exit_activation_gap h.genesis
      (h.beforePq) v.toNat vy
      found exit
    omega

/-- A key activated by C and absent at the split holds the activation reserve on C's run. -/
theorem created_start
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to C, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of C is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- C holds the key with an assigned activation epoch at most C's epoch.
    {v : ValidatorIndex} (activated : ∃ w, counted.validators.data[v.toNat]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ w.activationEpoch ≤ getCurrentEpoch counted)
    -- The key is beyond the registry of the split.
    (absent : split.validators.data.size ≤ v.toNat) :
    -- The run from the split reaches a state `z` first, and then C.
    ∃ (z : ForkedBeaconState preset) (pre : Run config checks ⟨fork, split⟩ z)
      (post : Run config checks z ⟨fork, counted⟩), tailC = pre.append post ∧
      -- The fork of `z` is at most the fork of C.
      z.fork ≤ fork ∧
      -- The epoch of `z` is at most C's epoch.
      (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch counted).toNat ∧
      -- The key is in the registry of `z`.
      v.toNat < z.state.validators.data.size ∧
      -- At that state the key's balance is at least `MAX_EFFECTIVE_BALANCE`.
      preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt z v.toNat ∧
      -- Its effective balance is at most its balance plus the downward band.
      effectiveAt z v.toNat ≤ actualBalanceAt z v.toNat + preset.downwardBand ∧
      -- Its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
      preset.MAX_EFFECTIVE_BALANCE.toNat ≤ effectiveAt z v.toNat ∧
      -- Its balance there is at most the credits that the scans count, block deposits among them.
      actualBalanceAt z v.toNat ≤ Internal.grossScan v.toNat highC pre +
        (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC pre) +
        (Internal.creditScan (fun _ => false) (fun s => decide (s = .consolidations)) v.toNat highC
          -- No block step of `pre` gives the key a gross credit.
          pre) + Internal.topUpScan pre highC v.toNat ∧ Internal.grossScan v.toNat highC pre = 0 ∧
      -- The key is idle on `pre`: an assigned activation epoch is past each state's next epoch.
      ∀ p ∈ pre.balancePath, ∀ w : Validator, p.state.validators.data[v.toNat]? = some w →
        w.activationEpoch ≠ FAR_FUTURE_EPOCH →
        (getCurrentEpoch p.state).toNat + 1 < w.activationEpoch.toNat := by
  classical
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  have shared : Run config checks g ⟨fork, split⟩ := toFin.append fromFin
  -- The key is activated at C, before its exit, and absent at the split.
  obtain ⟨w, foundC, neFar, lowC⟩ := activated
  have ordered := activated_ordered h fromFin tailC ⟨w, foundC, neFar, lowC⟩
  have splitAbsent : split.validators.data[v.toNat]? = none :=
    Array.getElem?_eq_none absent
  have pending : ∀ u, (⟨fork, split⟩ : ForkedBeaconState preset).state.validators.data[v.toNat]? =
      some u → (getCurrentEpoch (⟨fork, split⟩ : ForkedBeaconState preset).state).toNat + 1 <
        u.activationEpoch.toNat := fun u found => by
    simp only [splitAbsent] at found
    cases found
  obtain ⟨z, pre, post, v0, vy, splitEq, found0, foundY, sameAct, actEq, -⟩ :=
    Internal.Run.start_state tailC (.inl (h.beforePq)) h.window v.toNat pending
      ⟨w, foundC, neFar, lowC⟩ ordered
  obtain rfl := Option.some.inj (foundY.symm.trans foundC)
  have actNeFar : v0.activationEpoch ≠ FAR_FUTURE_EPOCH := fun same =>
    neFar (sameAct.symm.trans same)
  have zFork : z.fork ≤ fork := fork_le_of_chainSteps post.chainSteps
  have zEarly : z.fork < .pq := Nat.lt_of_le_of_lt zFork (h.beforePq)
  have actZ : (getCurrentEpoch z.state).toNat + 2 = v0.activationEpoch.toNat := by
    rw [sameAct]
    exact actEq
  -- At that state the key holds the activation reserve, which is positive.
  obtain ⟨-, funded, hysteresis, reserve⟩ :=
    Internal.Run.funded_at_start shared h.genesis h.caps h.aligned pre
      zEarly v.toNat found0 actNeFar actZ
  have zCounted : (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch counted).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
  -- The key has no balance at the start, and no credit scan counts a step before that state.
  have startZero : actualBalanceAt (⟨fork, split⟩ : ForkedBeaconState preset) v.toNat = 0 := by
    have matched : split.balances.data.size = split.validators.data.size :=
      (Run.invariant (Genesis.invariant h.genesis) shared).balancesMatch
    simp only [actualBalanceAt, Array.getElem?_eq_none (show
      split.balances.data.size ≤ v.toNat by omega), Option.map_none,
      Option.getD_none]
  -- the key is not yet active at a state before the one that sets its activation epoch
  have ahead : ∀ m : ForkedBeaconState preset, Run config checks m z → ∀ w : Validator,
      m.state.validators.data[v.toNat]? = some w → w.activationEpoch ≠ FAR_FUTURE_EPOCH →
        (getCurrentEpoch m.state).toNat + 1 < w.activationEpoch.toNat :=
    fun m run w found assigned => by
      obtain ⟨later, foundLater, life⟩ :=
        (run.registryLifecycle (.inl zEarly)).validators v.toNat w found
      have same : later = v0 := Option.some.inj (foundLater.symm.trans found0)
      subst same
      have act := life.activationEpoch assigned
      have mZ := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
      rw [← act]
      omega
  obtain ⟨noGross, walk⟩ := key_idle_walk h v.toNat v.toNat_lt highC (by omega)
    zEarly ahead
    startZero pre Run.nil
  refine ⟨z, pre, post, splitEq, zFork, zCounted,
    (Array.getElem?_eq_some_iff.mp found0).1, funded, hysteresis, reserve, by omega, noGross,
    fun p member => ?_⟩
  obtain ⟨-, r2, -⟩ := Internal.balancePath_endpoint pre (Run.nil : Run config checks z z) zFork
    member
  exact ahead p r2

/-- The activation reserve is positive. -/
theorem maxEffectiveBalance_pos
    (h : Setting config checks g split fin pulled anc counted V) :
    0 < preset.MAX_EFFECTIVE_BALANCE.toNat := by
  have newKey := h.facts.newKey .fusaka
  have size := h.facts.incrementSize
  by_contra zero
  have none : preset.MAX_EFFECTIVE_BALANCE.toNat = 0 := by omega
  rw [none] at newKey
  simp only [Nat.mul_zero, Nat.zero_div, Nat.zero_sub, Nat.le_zero] at newKey
  omega

/-- The consolidation credits of the shared segment and the run after it fit the due entries. -/
theorem cons_due_bound
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run reaches the finalized state from `g`.
    (shared : Run config checks g ⟨fork, fin⟩)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset) (beforePq : fork < .pq)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- A run goes from the split to a state `z`.
    {z : BeaconState preset fork} (tail : Run config checks ⟨fork, split⟩ ⟨fork, z⟩)
    -- The horizon of the recorded events.
    (high : ℕ)
    -- The state `z` is at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch z).toNat ≤ high + 1)
    -- The horizon plus two epochs is at most the finalized epoch plus the withdrawability delay.
    (withinDelay : high + 2 ≤ (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The balance events of the shared segment and of the run.
    {events eventsF : List (BalanceEvent preset)}
    -- The shared segment records `eventsF` up to the horizon.
    (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- The run records `events` up to the horizon.
    (replayed : tail.balanceEvents high = .ok events)
    -- A set `T` of keys.
    (T : Finset ValidatorIndex) :
    -- The consolidation credits of `T` on both runs are at most the source caps below.
    ∑ v ∈ T, Internal.consAmt (eventsF ++ events) v.toNat ≤
      -- They are the caps of the due entries of the finalized queue that target `T`.
      ((Internal.dueList fin high T).map fun v =>
        (maxEffectiveBalanceAtFork preset fork v).toNat).sum := by
  -- The run stays in the fork of the finalized state, so the bound holds at every fork.
  classical
  have whole := Apriori.Internal.balanceEvents_append fromFin tail high replayedF replayed
  -- Before Electra, a run has no consolidation event, so the credits are zero.
  by_cases electra : .pectra ≤ fork
  swap
  · -- before Electra, no event of the run from the finalized state is a consolidation
    have none := Run.no_consolidation_event_before_electra shared (fromFin.append tail) genesis
      (Nat.lt_of_not_le electra) high endEpoch whole
    refine (Finset.sum_eq_zero fun v _ => ?_).trans_le (Nat.zero_le _)
    rw [Internal.consAmt, List.filter_eq_nil_iff.mpr fun e member => by simpa using none e member]
    rfl
  have order := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (fromFin.append tail).chainSteps)
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    simp only at order
    omega
  have bound := Internal.Run.consolidation_credits_le_X_targets (config := config)
    (checks := checks) shared genesis caps (fromFin.append tail) electra (.inr (Nat.le_refl _))
    beforePq high
    whole endEpoch withinDelay delay (T.image UInt64.toNat)
  have injective : Function.Injective UInt64.toNat := fun _ _ same => UInt64.toNat_inj.mp same
  simp only [injective.mem_finset_image] at bound
  rw [← Finset.sum_image (f := fun i => Internal.consAmt (eventsF ++ events) i)
    (fun _ _ _ _ e => UInt64.toNat_inj.mp e)]
  unfold Internal.dueList
  simp only [electra, ↓reduceDIte]
  exact bound

/-- The keys that a consolidation of X's queue credits on C's run are at most its due entries. -/
theorem cons_keys_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The horizon of C's run.
    (highC : ℕ)
    -- C is at an epoch of at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The horizon `highC` is at most R's epoch.
    (highLe : highC ≤ (getCurrentEpoch pulled).toNat)
    -- The balance events of the shared segment and of C's run.
    {eventsF eventsC : List (BalanceEvent preset)}
    -- The shared segment records `eventsF` up to `highC`.
    (replayedF : fromFin.balanceEvents highC = .ok eventsF)
    -- C's run records `eventsC` up to `highC`.
    (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- A set `T` of keys.
    (T : Finset ValidatorIndex)
    -- Each key of `T` takes a consolidation credit on C's run.
    (credited : ∀ v ∈ T, 0 < Internal.consAmt eventsC v.toNat) :
    -- The number of keys of `T` is at most the count of due consolidation entries of `fin`.
    T.card ≤ (pinTerms config pulled anc fin).consolidationsXCount := by
  -- Each such key is the target of a due entry, and each entry names one target.
  classical
  have shallow := h.shallow
  obtain ⟨shared⟩ := h.toFin
  have each (v : ValidatorIndex) (hv : v ∈ T) : 1 ≤ Internal.dueAt fin highC {v} := by
    have bound := Internal.cons_due_bound h.genesis shared h.caps (h.beforePq)
      fromFin tailC highC endEpochC (by omega) replayedF replayedC {v}
    rw [Internal.dueAt_eq fin highC]
    by_contra none
    have empty : Internal.dueList fin highC {v} = [] := List.length_eq_zero_iff.mp (by
      omega)
    simp only [Finset.sum_singleton, empty, List.map_nil, List.sum_nil] at bound
    have positive := credited v hv
    unfold Internal.consAmt at positive bound
    simp only [List.filter_append, List.map_append, List.sum_append] at bound
    omega
  calc T.card = ∑ v ∈ T, 1 := by simp
    _ ≤ ∑ v ∈ T, Internal.dueAt fin highC {v} := Finset.sum_le_sum each
    _ = Internal.dueAt fin highC T := dueAt_sum fin highC T
    _ ≤ (Internal.dueList fin (getCurrentEpoch pulled).toNat T).length := by
      rw [Internal.dueAt_eq fin highC]
      exact dueList_length_mono fin highLe T
    _ ≤ _ := by
      unfold pinTerms
      dsimp only
      -- Before Electra there is no queue, so there are no due entries.
      by_cases electra : .pectra ≤ fork
      · simp only [shallow, electra, ↓reduceIte, ↓reduceDIte]
        simpa using Internal.dueList_sum_le_all fin electra (getCurrentEpoch pulled).toNat T
          fun _ => 1
      · simp [Internal.dueList, electra]

/-- The consolidation budget sums the source caps of due entries in X's queue. -/
theorem consolidationsX_eq
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) :
    -- The consolidation budget is the sum of the caps of the sources picked below.
    (pinTerms config pulled anc fin).consolidationsX =
      -- The sources are the validators that the finalized pending consolidations name.
      (((((fin.pendingConsolidations electra).data.toList.filterMap fun c =>
        fin.validators.data[c.sourceIndex.toNat]?).filter fun v =>
          -- A source counts if it is unslashed and withdrawable by the epoch after R's.
          !v.slashed &&
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1)).map
            -- Each source counts its largest effective balance at the fork.
            fun v => (maxEffectiveBalanceAtFork preset fork v).toNat)).sum := by
  -- The budget is zero beyond the withdrawal delay, so the setting's shallow window selects them.
  have shallow := h.shallow
  unfold pinTerms
  dsimp only
  simp only [shallow, electra, ↓reduceIte, ↓reduceDIte]

/-- Before Electra there is no consolidation queue, so the consolidation budget is zero. -/
theorem consolidationsX_of_pre (before : ¬ .pectra ≤ fork) :
    (pinTerms config pulled anc fin).consolidationsX = 0 := by
  unfold pinTerms
  dsimp only
  simp [before]

/-- The source caps are whole increments, so their sum is too. -/
theorem consolidationsX_aligned
    (h : Setting config checks g split fin pulled anc counted V) :
    (pinTerms config pulled anc fin).consolidationsX % preset.EFFECTIVE_BALANCE_INCREMENT.toNat =
      0 := by
  by_cases electra : .pectra ≤ fork
  swap
  · rw [Internal.consolidationsX_of_pre electra]
    exact Nat.zero_mod _
  rw [Internal.consolidationsX_eq h electra]
  apply Nat.mod_eq_zero_of_dvd
  refine List.dvd_sum fun x hx => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
  have := congrArg UInt64.toNat (maxEffectiveBalanceAtFork_aligned (fork := fork) h.aligned v)
  exact Nat.dvd_of_mod_eq_zero (by simpa [UInt64.toNat_mod] using this)

/-- The caps of the due entries of any targets, read at the call, fit the consolidation budget.

Before Electra there are no due entries. -/
theorem dueList_caps_le (h : Setting config checks g split fin pulled anc counted V)
    (T : Finset ValidatorIndex) :
    ((Internal.dueList fin (getCurrentEpoch pulled).toNat T).map fun v =>
        (maxEffectiveBalanceAtFork preset fork v).toNat).sum ≤
      (pinTerms config pulled anc fin).consolidationsX := by
  by_cases electra : .pectra ≤ fork
  · exact (Internal.dueList_sum_le_all fin electra (getCurrentEpoch pulled).toNat T fun v =>
      (maxEffectiveBalanceAtFork preset fork v).toNat).trans
        (Internal.consolidationsX_eq h electra).symm.le
  · simp [Internal.dueList, electra]

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key with no due consolidation entry takes no consolidation credit on C's run or before it. -/
theorem consAmt_zero
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared segment.
    {eventsF : List (BalanceEvent preset)}
    -- The shared segment records `eventsF` for its steps that start by the epoch after R's.
    (replayedF : fromFin.balanceEvents (getCurrentEpoch pulled).toNat = .ok eventsF)
    -- A state `ending`.
    {ending : BeaconState preset fork}
    -- A run goes from the split to `ending`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, ending⟩)
    -- The horizon of that run.
    (highC : ℕ)
    -- The state `ending` is at an epoch of at most `highC + 1`.
    (endEpochC : (getCurrentEpoch ending).toNat ≤ highC + 1)
    -- The state `ending` is at an epoch of at most one past R's.
    (near : (getCurrentEpoch ending).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- The run records `eventsC` up to `highC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- A key `v` that no due consolidation entry of the finalized state targets up to `highC`.
    (v : ValidatorIndex) (none : Internal.dueAt fin highC {v} = 0) :
    -- The key `v` takes no consolidation credit on either run.
    Internal.consAmt eventsF v.toNat + Internal.consAmt eventsC v.toNat = 0 := by
  -- The horizon of the due entries is cut to R's epoch, which C's replay does not read.
  classical
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have later := UInt64.le_iff_toNat_le.mp h.later
  have ahead : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch ending).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tailC.chainSteps)
  obtain ⟨hc, hhc⟩ : ∃ hc, hc = min highC (getCurrentEpoch pulled).toNat := ⟨_, rfl⟩
  rw [balanceEvents_eq_of_endpoint_le fromFin (localHigh := hc) (by simp only; omega)
    (by simp only; omega)] at replayedF
  rw [balanceEvents_eq_of_endpoint_le tailC (localHigh := hc) (by simp only; omega)
    (by simp only; omega)] at replayedC
  obtain ⟨shared⟩ := h.toFin
  have bound := Internal.cons_due_bound h.genesis shared h.caps (h.beforePq)
    fromFin tailC hc (by omega) (by have := h.shallow; omega)
    replayedF replayedC {v}
  have empty : Internal.dueList fin hc {v} = [] := List.length_eq_zero_iff.mp (by
    have := dueList_length_mono fin (show hc ≤ highC by omega) {v}
    rw [Internal.dueAt_eq fin highC] at none
    omega)
  simp only [Finset.sum_singleton, empty, List.map_nil, List.sum_nil] at bound
  unfold Internal.consAmt at bound ⊢
  simp only [List.filter_append, List.map_append, List.sum_append] at bound
  omega

/-- The caps of a list of validators are at least the maximum effective balance each. -/
theorem cap_floor_sum (h : Setting config checks g split fin pulled anc counted V)
    (l : List Validator) :
    preset.MAX_EFFECTIVE_BALANCE.toNat * l.length ≤
      (l.map fun v => (maxEffectiveBalanceAtFork preset fork v).toNat).sum := by
  have := List.length_nsmul_le_sum
    (l.map fun v => (maxEffectiveBalanceAtFork preset fork v).toNat)
    preset.MAX_EFFECTIVE_BALANCE.toNat (by
      simp only [List.mem_map]
      rintro _ ⟨v, -, rfl⟩
      exact UInt64.le_iff_toNat_le.mp
        (Internal.minimum_cap h.caps v))
  simpa [smul_eq_mul, Nat.mul_comm] using this

/-- A sum over a subset can be extended by zero to use the ambient set's pointwise bounds. -/
theorem sum_eq_costKeys {M : Type*} [AddCommMonoid M] {S W : Finset ValidatorIndex}
    (sub : S ⊆ W) (f : ValidatorIndex → M) :
    ∑ v ∈ S, f v = ∑ v ∈ W, if v ∈ S then f v else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub]

/-- The consolidation credits of C's branch fit the caps of due entries at the finalized state. -/
theorem budget_consolidations_base
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to R, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of R is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    {eventsF : List (BalanceEvent preset)}
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- The horizon `high` is at most R's epoch.
    (highLeR : high ≤ (getCurrentEpoch pulled).toNat)
    -- C's run goes from the split to C, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of C is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    {eventsC : List (BalanceEvent preset)}
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The horizon `highC` is at most R's epoch.
    (highLe : highC ≤ (getCurrentEpoch pulled).toNat) :
    -- The consolidation credits of the staying and joined keys come first.
    (((∑ v ∈ (stayingKeys pulled counted V), Internal.consAmt eventsC v.toNat) +
      (∑ v ∈ (joinedKeys pulled counted), Internal.consAmt eventsC v.toNat) +
      -- A key of `V` and a previous-only key weigh three, and the others one.
      3 * (∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat) +
      3 * (∑ v ∈ V, Internal.consAmt events v.toNat) +
      -- A whistleblower's share of the newly slashed keys' amounts is added.
      Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.consAmt eventsC
        v.toNat) +
      -- A due entry that names a newly or created slashed key adds its band.
      (∑ v ∈ newlySlashed pulled counted split, Internal.bandX fin highC v.toNat) +
      -- The same share of the created slashed keys' amounts is added.
      Internal.wShare preset fork (∑ v ∈ createdSlashed counted split, Internal.consAmt eventsC
        v.toNat) +
      -- The bands of the due entries that name a created slashed key are added.
      (∑ v ∈ createdSlashed counted split, Internal.bandX fin highC v.toNat) +
      -- The share of the shared-run amounts of newly slashed keys with an early exit is added.
      Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split with
        -- Such a key has an exit epoch at R of at most the finalized state's epoch.
        (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true,
          Internal.consAmt eventsF v.toNat) +
      -- The bands of the due entries that name such a key, up to horizon `high`, are added.
      (∑ v ∈ newlySlashed pulled counted split with
        (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true, Internal.bandX fin high
          v.toNat)) +
      -- Each due entry in X's queue adds one upward rounding band, for its target's rise.
      preset.upwardBand * (Internal.dueAt fin highC (stayingKeys pulled counted V) +
        Internal.dueAt fin highC (joinedKeys pulled counted) + 3 * Internal.dueAt fin highC
          (previousOnlyKeys counted V) +
        3 * Internal.dueAt fin high V) ≤
        -- The bound is 3.3 times the caps of the due entries at X, rounded up.
        (33 * (pinTerms config pulled anc fin).consolidationsX + 9) / 10) ∧
      (∑ v ∈ (stayingKeys pulled counted V), Internal.consAmt eventsC v.toNat) +
        (∑ v ∈ (joinedKeys pulled counted), Internal.consAmt eventsC v.toNat) +
        -- Three times those of the previous-only keys are added.
        3 * (∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat) ≤
      -- The bound is three times the caps of the due entries at X.
      3 * (pinTerms config pulled anc fin).consolidationsX := by
  -- The run from the finalized block's state X to C's state has the run from the split as its tail.
  classical
  -- The charge is zero beyond the withdrawal delay, so this bound needs a shallow call.
  have shallow := h.shallow
  have finEpoch : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitPulled : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  obtain ⟨eventsFin, replayedFin⟩ := fromFin.balanceEvents_ok_any_fork highC
  have sameF : eventsFin = eventsF := by
    have splitC := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tailC.chainSteps)
    simp only at splitC
    have same := DirectSafety.Apriori.Internal.balanceEvents_eq_of_endpoint_le fromFin
      (high := highC) (localHigh := high)
      (by simp only; omega) (by simp only; omega)
    rw [same, replayedF] at replayedFin
    exact (Except.ok.inj replayedFin).symm
  subst sameF
  obtain ⟨Kall, hKall⟩ : ∃ K : Finset ValidatorIndex,
      K = stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled counted ∪
        newlySlashed pulled counted split ∪
        createdSlashed counted split := ⟨_, rfl⟩
  obtain ⟨shared⟩ := h.toFin
  -- The bound is over the whole run from X, and the run to R bounds the credits to `V` alike.
  have boundC := Internal.cons_due_bound h.genesis shared h.caps (h.beforePq)
    fromFin tailC highC endEpochC (by omega) replayedFin replayedC Kall
  have boundR := Internal.cons_due_bound h.genesis shared h.caps (h.beforePq)
    fromFin tail high endEpoch (by omega) replayedF replayed V
  -- The shared segment's amounts of the newly slashed keys that exited before the finalized epoch.
  set S' := (newlySlashed pulled counted split).filter fun v =>
    (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true with hS'
  have subS : S' ⊆ Kall := fun v hv => by
    rw [hKall]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hv).1)
  have amountC : (∑ v ∈ Kall, Internal.consAmt eventsC v.toNat) + (∑ v ∈ S', Internal.consAmt
    eventsFin v.toNat) ≤
      ((Internal.dueList fin highC Kall).map fun v =>
        (maxEffectiveBalanceAtFork preset fork v).toNat).sum := by
    rw [sum_eq_costKeys subS, ← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) boundC
    simp only [Internal.consAmt, List.filter_append, List.map_append, List.sum_append]
    split_ifs <;> omega
  have amountR : (∑ v ∈ V, Internal.consAmt events v.toNat) ≤
      ((Internal.dueList fin high V).map fun v =>
        (maxEffectiveBalanceAtFork preset fork v).toNat).sum := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) boundR
    simp only [Internal.consAmt, List.filter_append, List.map_append, List.sum_append]
    exact Nat.le_add_left _ _
  -- The target sets are disjoint.
  obtain ⟨d45, d46, d56, -, -, -⟩ := Internal.classes_disjoint h
  have d456 : Disjoint (stayingKeys pulled counted V ∪ previousOnlyKeys counted V) (joinedKeys
      pulled
    counted) :=
    Finset.disjoint_union_left.mpr ⟨d46, d56⟩
  -- The newly and created slashed keys are slashed at C, so they are in no class and not in `V`.
  obtain ⟨dS, dVS⟩ := newlySlashed_disjoint h
  obtain ⟨dC, dVC⟩ := createdSlashed_disjoint h
  -- `V` and the classes are disjoint, so their union's sum fits the source caps of the due entries.
  have dKV : Disjoint Kall V := by
    rw [hKall, Finset.disjoint_left]
    intro v hk hv
    simp only [Finset.mem_union] at hk
    rcases hk with (((h4 | h5) | h6) | hS) | hC
    · simp only [stayingKeys, Finset.mem_filter] at h4
      exact h4.2.2.2 hv
    · simp only [previousOnlyKeys, Finset.mem_filter] at h5
      exact h5.2.2 hv
    · simp only [joinedKeys, Finset.mem_filter] at h6
      exact h6.2.2 (h.voting v hv).1
    · exact Finset.disjoint_left.mp dVS hv hS
    · exact Finset.disjoint_left.mp dVC hv hC
  -- The amounts and the entries split over the three sets of C's keys.
  have splitAmount : (∑ v ∈ Kall, Internal.consAmt eventsC v.toNat) =
      (∑ v ∈ stayingKeys pulled counted V, Internal.consAmt eventsC v.toNat) +
        (∑ v ∈ previousOnlyKeys counted V, Internal.consAmt eventsC v.toNat) +
        (∑ v ∈ joinedKeys pulled counted, Internal.consAmt eventsC v.toNat) +
        (∑ v ∈ newlySlashed pulled counted split, Internal.consAmt eventsC v.toNat) +
        (∑ v ∈ createdSlashed counted split, Internal.consAmt eventsC v.toNat) := by
    rw [hKall, Finset.sum_union dC, Finset.sum_union dS, Finset.sum_union d456,
      Finset.sum_union d45]
  have splitEntries (H : ℕ) : (Internal.dueList fin H Kall).length =
      (Internal.dueList fin H (stayingKeys pulled counted V)).length +
        (Internal.dueList fin H (previousOnlyKeys counted V)).length +
        (Internal.dueList fin H (joinedKeys pulled counted)).length +
        (Internal.dueList fin H (newlySlashed pulled counted split)).length +
        (Internal.dueList fin H (createdSlashed counted split)).length := by
    rw [hKall, dueList_length_union fin H dC, dueList_length_union fin H dS,
      dueList_length_union fin H d456, dueList_length_union fin H d45]
  -- The caps of the due entries are at least `MAX_EFFECTIVE_BALANCE` each.
  have floorC := Internal.cap_floor_sum h (Internal.dueList fin (getCurrentEpoch
    pulled).toNat Kall)
  have floorR := Internal.cap_floor_sum h (Internal.dueList fin high V)
  -- Both runs charge entries of X's queue, at most those that `consolidationsX` counts.
  have total : ((Internal.dueList fin (getCurrentEpoch pulled).toNat Kall).map fun v =>
        (maxEffectiveBalanceAtFork preset fork v).toNat).sum +
      ((Internal.dueList fin high V).map fun v =>
        (maxEffectiveBalanceAtFork preset fork v).toNat).sum ≤
      (pinTerms config pulled anc fin).consolidationsX := by
    have laterR := Internal.dueList_sum_mono fin highLeR V
      (fun v => (maxEffectiveBalanceAtFork preset fork v).toNat)
    have union := dueList_sum_union fin (getCurrentEpoch pulled).toNat dKV
      (fun v => (maxEffectiveBalanceAtFork preset fork v).toNat)
    have all := Internal.dueList_caps_le h (Kall ∪ V)
    omega
  have laterC := Internal.dueList_sum_mono fin highLe Kall
    (fun v => (maxEffectiveBalanceAtFork preset fork v).toNat)
  -- Whole, the due caps of C's keys fit `consolidationsX`, so the weighted amounts fit three of it.
  have whole : (∑ v ∈ (stayingKeys pulled counted V), Internal.consAmt eventsC v.toNat) +
      (∑ v ∈ (joinedKeys pulled counted), Internal.consAmt eventsC v.toNat) +
      3 * (∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat) ≤
      3 * (pinTerms config pulled anc fin).consolidationsX := by
    omega
  refine ⟨?_, whole⟩
  -- An entry costs its cap at X, at least `MAX_EFFECTIVE_BALANCE`, so three bands fit 3/10 of it.
  have bandLen : (Internal.dueList fin highC (newlySlashed pulled counted split)).length +
      (Internal.dueList fin highC (createdSlashed counted split)).length +
      (Internal.dueList fin highC (stayingKeys pulled counted V)).length +
      (Internal.dueList fin highC (joinedKeys pulled counted)).length +
      3 * (Internal.dueList fin highC (previousOnlyKeys counted V)).length +
      (Internal.dueList fin high S').length ≤
        3 * (Internal.dueList fin (getCurrentEpoch pulled).toNat Kall).length := by
    have union := splitEntries (getCurrentEpoch pulled).toNat
    have m4 := dueList_length_mono fin highLe (stayingKeys pulled counted V)
    have m5 := dueList_length_mono fin highLe (previousOnlyKeys counted V)
    have m6 := dueList_length_mono fin highLe (joinedKeys pulled counted)
    have mS := dueList_length_mono fin highLe (newlySlashed pulled counted split)
    have mC := dueList_length_mono fin highLe (createdSlashed counted split)
    have mF := (dueList_length_mono fin highLeR S').trans
      (dueList_length_subset fin (getCurrentEpoch pulled).toNat
        (Finset.filter_subset _ _ : S' ⊆ newlySlashed pulled counted split))
    omega
  -- A whistleblower's share is at most the amounts it is taken from.
  have shareF := Internal.wShare_le (fork := fork) h.facts (∑ v ∈ S', Internal.consAmt eventsFin
    v.toNat)
  have shareS := Internal.wShare_le (fork := fork) h.facts
    (∑ v ∈ newlySlashed pulled counted split, Internal.consAmt eventsC v.toNat)
  have shareC := Internal.wShare_le (fork := fork) h.facts
    (∑ v ∈ createdSlashed counted split, Internal.consAmt eventsC v.toNat)
  rw [Internal.bandX_sum fin highC (newlySlashed pulled counted split),
    Internal.bandX_sum fin highC (createdSlashed counted split), Internal.bandX_sum fin
      high S']
  rw [Internal.dueAt_eq fin highC, Internal.dueAt_eq fin highC, Internal.dueAt_eq
    fin highC,
    Internal.dueAt_eq fin highC, Internal.dueAt_eq fin highC, Internal.dueAt_eq fin high,
    Internal.dueAt_eq fin high]
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  generalize (Internal.dueList fin highC (stayingKeys pulled counted V)).length = d4 at *
  generalize (Internal.dueList fin highC (previousOnlyKeys counted V)).length = d5 at *
  generalize (Internal.dueList fin highC (joinedKeys pulled counted)).length = d6 at *
  generalize (Internal.dueList fin highC (newlySlashed pulled counted split)).length =
      dS' at *
  generalize (Internal.dueList fin highC (createdSlashed counted split)).length = dC' at *
  generalize (∑ v ∈ newlySlashed pulled counted split, Internal.consAmt eventsC v.toNat) = aS at *
  generalize Internal.wShare preset fork aS = wS at *
  generalize (∑ v ∈ createdSlashed counted split, Internal.consAmt eventsC v.toNat) = aC at *
  generalize Internal.wShare preset fork aC = wC at *
  generalize (Internal.dueList fin high S').length = dF at *
  generalize (∑ v ∈ S', Internal.consAmt eventsFin v.toNat) = aF at *
  generalize Internal.wShare preset fork aF = wF at *
  generalize (Internal.dueList fin (getCurrentEpoch pulled).toNat Kall).length = dK at *
  generalize (Internal.dueList fin high V).length = dV at *
  generalize ((Internal.dueList fin highC Kall).map fun v =>
    (maxEffectiveBalanceAtFork preset fork v).toNat).sum = PK' at *
  generalize ((Internal.dueList fin (getCurrentEpoch pulled).toNat Kall).map fun v =>
    (maxEffectiveBalanceAtFork preset fork v).toNat).sum = PK at *
  generalize ((Internal.dueList fin high V).map fun v =>
    (maxEffectiveBalanceAtFork preset fork v).toNat).sum = PV at *
  generalize (pinTerms config pulled anc fin).consolidationsX = cX at *
  have bandsK : preset.upwardBand * dS' + preset.upwardBand * dC' +
      preset.upwardBand * (d4 + d6 + 3 * d5 + 3 * dV) + preset.upwardBand * dF ≤
        3 * (preset.upwardBand * (dK + dV)) := by
    have : dS' + dC' + (d4 + d6 + 3 * d5 + 3 * dV) + dF ≤ 3 * (dK + dV) := by omega
    calc preset.upwardBand * dS' + preset.upwardBand * dC' +
          preset.upwardBand * (d4 + d6 + 3 * d5 + 3 * dV) + preset.upwardBand * dF
        = preset.upwardBand * (dS' + dC' + (d4 + d6 + 3 * d5 + 3 * dV) + dF) := by ring
      _ ≤ preset.upwardBand * (3 * (dK + dV)) := Nat.mul_le_mul_left _ this
      _ = 3 * (preset.upwardBand * (dK + dV)) := by ring
  have bandsM : 10 * (preset.upwardBand * (dK + dV)) ≤
      preset.MAX_EFFECTIVE_BALANCE.toNat * dK + preset.MAX_EFFECTIVE_BALANCE.toNat * dV := by
    calc 10 * (preset.upwardBand * (dK + dV))
        = (10 * preset.upwardBand) * (dK + dV) := by ring
      _ ≤ preset.MAX_EFFECTIVE_BALANCE.toNat * (dK + dV) := Nat.mul_le_mul_right _ h.facts.band
      _ = preset.MAX_EFFECTIVE_BALANCE.toNat * dK + preset.MAX_EFFECTIVE_BALANCE.toNat * dV :=
        Nat.mul_add _ _ _
  omega

/-- The weighted consolidation credits and bands of the key classes fit `33 / 10` of the budget. -/
theorem budget_consolidations
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's branch runs from the split to R.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- The horizon of R's branch.
    (high : ℕ)
    -- R is at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- R's branch records `events` up to `high`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The shared segment records `eventsF` up to `high`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- The horizon `high` is at most R's epoch.
    (highLeR : high ≤ (getCurrentEpoch pulled).toNat)
    -- C's run goes from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The horizon of C's run.
    (highC : ℕ)
    -- C is at an epoch of at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- C's run records `eventsC` up to `highC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The horizon `highC` is at most R's epoch.
    (highLe : highC ≤ (getCurrentEpoch pulled).toNat) :
    -- The first term is the consolidation credits of the staying keys on C's run.
    ((∑ v ∈ (stayingKeys pulled counted V), Internal.consAmt eventsC v.toNat) +
      -- Add those of the joined keys.
      (∑ v ∈ (joinedKeys pulled counted), Internal.consAmt eventsC v.toNat) +
      -- Add three times those of the previous-only keys.
      3 * (∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat) +
      -- Add three times those of the voters `V` on R's branch.
      3 * (∑ v ∈ V, Internal.consAmt events v.toNat) +
      -- Add a whistleblower share of those of the newly slashed keys.
      Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.consAmt eventsC
        v.toNat) +
      -- Add the band of each due entry that targets a newly slashed key.
      (∑ v ∈ newlySlashed pulled counted split, Internal.bandX fin highC v.toNat) +
      -- Add a whistleblower share of those of the created slashed keys.
      Internal.wShare preset fork (∑ v ∈ createdSlashed counted split, Internal.consAmt eventsC
        v.toNat) +
      -- Add the band of each due entry that targets a created slashed key.
      (∑ v ∈ createdSlashed counted split, Internal.bandX fin highC v.toNat) +
      -- Add a whistleblower share of the shared segment's credits of those exited by `fin`'s epoch.
      Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split with
        (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true,
          Internal.consAmt eventsF v.toNat) +
      -- Add the band of each due entry up to `high` that targets those keys.
      (∑ v ∈ newlySlashed pulled counted split with
        (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true, Internal.bandX fin high
          v.toNat)) +
      -- Add an upward band per due entry targeting each class, with the weights above.
      preset.upwardBand * (Internal.dueAt fin highC (stayingKeys pulled counted V) +
        Internal.dueAt fin highC (joinedKeys pulled counted) + 3 * Internal.dueAt fin highC
          (previousOnlyKeys counted V) +
        3 * Internal.dueAt fin high V) ≤
        -- The total is at most `33 / 10` of the consolidation budget, rounded up.
        (33 * (pinTerms config pulled anc fin).consolidationsX + 9) / 10 := by
  exact
      (Internal.budget_consolidations_base h fromFin tail high endEpoch replayed replayedF
          highLeR
    tailC highC
    endEpochC replayedC highLe).1

/-- The joined keys whose exit started on R's branch after the split. -/
theorem budget_exitedR :
    (∑ v ∈ (joinedKeys pulled counted) with (pinTerms config pulled anc fin).exitedRB v.toNat =
      true,
      (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) ≤
        (pinTerms config pulled anc fin).exitedR := by
  rw [Internal.exitedR_eq]
  refine voters_sum_le (fun i => balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
    fun v hv => ?_
  have flag := (Finset.mem_filter.mp hv).2
  obtain ⟨w, found⟩ := Internal.validator_of_flag (state := pulled) (i := v.toNat) (Or.inl flag)
  exact Internal.mem_positions_filter config pulled anc fin found flag

/-- Three sets with disjoint keys: the weights one, three and one are at most three. -/
theorem weighted_le {A B C : Finset ValidatorIndex} (f : ValidatorIndex → ℕ)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    ∑ v ∈ A, f v + 3 * ∑ v ∈ B, f v + ∑ v ∈ C, f v ≤ 3 * ∑ v ∈ A ∪ B ∪ C, f v := by
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨ac, bc⟩), Finset.sum_union ab]
  omega

/-- The branch slashing test uses the key's slashed flag and withdrawable epoch. -/
theorem slashedRB_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) (i : ℕ) :
    (pinTerms config state ancestor finalizedState).slashedRB i =
      decide ((((state.validators.data[i]?).map (·.slashed)).getD false = true) ∧
        ((state.validators.data[i]?).any fun v => decide (
          ancestor.finalizedCheckpoint.epoch.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
            v.withdrawableEpoch.toNat)) = true) := rfl

/-- A key that the pin counts as slashed on this branch holds a position of the registry. -/
private theorem slashedRB_lt (config : Config)
    (state ancestor finalizedState : BeaconState preset fork)
    {i : ℕ} (h : (pinTerms config state ancestor finalizedState).slashedRB i = true) :
    i < state.validators.data.size := by
  by_contra out
  have none : state.validators.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt out)
  rw [Internal.slashedRB_eq] at h
  simp [none] at h

/-- A slashed key counts toward the branch charge if its withdrawable epoch is late enough.

That epoch must be a slashing vector past the finalized epoch. -/
theorem slashedRB_of_withdrawable (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) {i : ℕ} {w : Validator}
    (found : state.validators.data[i]? = some w) (slashed : w.slashed = true)
    (late : ancestor.finalizedCheckpoint.epoch.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      w.withdrawableEpoch.toNat) :
    (pinTerms config state ancestor finalizedState).slashedRB i = true := by
  rw [Internal.slashedRB_eq]
  simpa [found, slashed] using late

/-- A key unslashed at `c` and slashed later on a run has a late withdrawable epoch. -/
private theorem withdrawable_of_clean_run
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- A key at position `i`.
    (i : ℕ)
    -- The key `i` is a position of the registry of a state `c`.
    {c : BeaconState preset fork} (inside : i < c.validators.data.size)
    -- The key `i` is unslashed at `c`.
    (clean : ∀ u, c.validators.data[i]? = some u → u.slashed = false)
    -- A run goes from `c` to a state `a`.
    {a : ForkedBeaconState preset} (run : Run config checks ⟨fork, c⟩ a)
    -- The key's record at `a` is `u`.
    (u : Validator) (foundU : a.state.validators.data[i]? = some u)
    -- The record `u` is slashed.
    (flag : u.slashed = true) :
    -- Its withdrawable epoch is at least the epoch of `c` plus the length of the slashings vector.
    (getCurrentEpoch c).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      u.withdrawableEpoch.toNat := by
  obtain ⟨uC, foundC⟩ : ∃ uC, c.validators.data[i]? = some uC :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  have lower := (run.newly_slashed_withdrawableEpoch caps
    delay i uC u foundC foundU (clean uC foundC) flag).2
  simp only at lower
  exact lower

/-- The branch charge counts a key unslashed at the split and slashed at R.

R slashes it after the split, so its withdrawable epoch is a slashing vector past the split's. -/
theorem slashedRB_of_newly_slashed
    (h : Setting config checks g split fin pulled anc counted V) {i : ℕ} {s w : Validator}
    (foundS : split.validators.data[i]? = some s)
    (foundP : pulled.validators.data[i]? = some w) (cleanS : s.slashed = false)
    (slashedP : w.slashed = true) :
    (pinTerms config pulled anc fin).slashedRB i = true := by
  obtain ⟨tail⟩ := h.toPulled
  have finSplit := UInt64.le_iff_toNat_le.mp h.finalized
  have delayed := withdrawable_of_clean_run h.caps (Internal.Setting.delay h) i
    (Array.getElem?_eq_some_iff.mp foundS).1
    (fun u found => by rw [foundS] at found; cases found; exact cleanS) tail w foundP
    slashedP
  exact Internal.slashedRB_of_withdrawable config pulled anc fin foundP slashedP (by omega)

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The exit of a counted voter of the finalized registry is late at R.

The voter is not active at `counted` since an exit before the finalized epoch is excluded.

Its exit at R is then at least the finalized epoch, so it is late for the whole run. -/
theorem voter_late (h : Setting config checks g split fin pulled anc counted V)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (v : ValidatorIndex) (voter : v ∈ countedQuorum counted) :
    ∀ w, pulled.validators.data[v.toNat]? = some w →
      (getCurrentEpoch pulled).toNat + 1 <
        w.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  classical
  intro wP foundP
  obtain ⟨tailC⟩ := h.toCounted
  have calledNat := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have laterNat := UInt64.le_iff_toNat_le.mp h.later
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    epoch_le_of_slot_le fin.slot split.slot (Run.slot_le fromFin)
  have within := h.countedIndexable
  have inQ := voter
  simp only [countedQuorum, quorumVoters, Finset.mem_filter, List.mem_toFinset,
      List.mem_append] at inQ
  obtain ⟨listed, -⟩ := inQ
  obtain ⟨uC, foundC, activeC⟩ : ∃ uC, counted.validators.data[v.toNat]? = some uC ∧
      (isActiveValidator uC (getCurrentEpoch counted) = true ∨
        isActiveValidator uC (getPreviousEpoch counted) = true) := by
    rcases listed with now | before
    · obtain ⟨u, foundU, act⟩ := (mem_getActiveValidatorIndices_of_indexable within).mp now
      exact ⟨u, foundU, .inl act⟩
    · obtain ⟨u, foundU, act⟩ := (mem_getActiveValidatorIndices_of_indexable within).mp before
      exact ⟨u, foundU, .inr act⟩
  -- the voter's exit at R is not before the finalized epoch, so it is late for the whole run
  have short := Internal.window_short h
  by_cases exitedFin : wP.exitEpoch.toNat < (getCurrentEpoch fin).toNat
  · exfalso
    obtain ⟨uF', foundF', sameExit⟩ := Internal.exit_kept_of_le_fin h foundP (Nat.le_of_lt
      exitedFin)
    have exitNat : uF'.exitEpoch.toNat = wP.exitEpoch.toNat := congrArg UInt64.toNat sameExit
    have assigned : uF'.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      have far1 := getCurrentEpoch_succ_lt_farFuture h.twoSlots fin
      have far2 := congrArg UInt64.toNat far
      omega
    have previous := getPreviousEpoch_toNat counted
    have idle : ∀ e : Epoch, uF'.exitEpoch ≤ e → isActiveValidator uC e = false :=
      fun e reached => by
        have inactive :=
          Internal.inactive_from_exit (fromFin.append tailC) h.caps foundF' assigned
            reached
        cases act : isActiveValidator uC e
        · rfl
        · exact absurd (inactive.symm.trans (isActiveAt_eq_true_iff.mpr ⟨uC, foundC, act⟩))
            Bool.false_ne_true
    rcases activeC with act | act
    · rw [idle (getCurrentEpoch counted) (UInt64.le_iff_toNat_le.mpr (by omega))] at act
      exact Bool.false_ne_true act
    · rw [idle (getPreviousEpoch counted) (UInt64.le_iff_toNat_le.mpr (by omega))] at act
      exact Bool.false_ne_true act
  · omega

/-- A key whose exit at R is at or after the finalized epoch is late for the whole run.

The call's cutoff is within the withdrawal delay of the finalized epoch.

The same restriction applies to a counted voter. -/
theorem late_of_exitAfterFin (h : Setting config checks g split fin pulled anc counted V)
    (i : ℕ) (exitAfterFin : ∀ w, pulled.validators.data[i]? = some w →
      (getCurrentEpoch fin).toNat ≤ w.exitEpoch.toNat) :
    ∀ w, pulled.validators.data[i]? = some w →
      (getCurrentEpoch pulled).toNat + 1 <
        w.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  intro w found
  have after := exitAfterFin w found
  have short := Internal.window_short h
  omega

/-- A counted voter is unslashed at the split.

It is unslashed at `counted`, and a slashing stays. -/
theorem voter_unslashed (h : Setting config checks g split fin pulled anc counted V)
    (v : ValidatorIndex) (voter : v ∈ countedQuorum counted) :
    (split.validators.data[v.toNat]?.map (·.slashed)).getD false = false := by
  obtain ⟨tailC⟩ := h.toCounted
  have unslashedC := (Finset.mem_filter.mp (voter : v ∈ quorumVoters counted)).2
  obtain ⟨uC, foundC, -, -⟩ := Internal.activated_of_quorum h.countedIndexable voter
  have cleanC : uC.slashed = false := by simpa [foundC] using unslashedC
  cases foundS : split.validators.data[v.toNat]? with
  | none => rfl
  | some uS =>
    simp [Internal.unslashed_of_run tailC foundS (fun u read => by
      rw [foundC] at read
      cases read
      exact cleanC)]

/-- A key slashed at R after a state of its run, where it is unslashed, is withdrawable late. -/
theorem slashed_withdrawable_of_clean
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A state `d`.
    {d : BeaconState preset fork}
    -- A run goes from `d` to R.
    (run : Run config checks ⟨fork, d⟩ ⟨fork, pulled⟩)
    -- A key `v`.
    (v : ValidatorIndex)
    -- The key `v` is unslashed at `d`.
    (clean : ∀ u, d.validators.data[v.toNat]? = some u → u.slashed = false)
    -- The key `v` is a position of the registry of `d`.
    (inside : v.toNat < d.validators.data.size)
    -- The state `d` is at or after the epoch of the finalized checkpoint of `anc`.
    (finalized : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch d) :
    -- Take the key's record `w` at R, and suppose it is slashed.
    ∀ w, pulled.validators.data[v.toNat]? = some w → w.slashed = true →
      -- Its withdrawable epoch is at least a slashings vector past that checkpoint's epoch.
      anc.finalizedCheckpoint.epoch.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        w.withdrawableEpoch.toNat := by
  -- The state is at or after the finalized epoch, so the pin counts the slashing.
  intro wP foundP slashedP
  have newly := withdrawable_of_clean_run h.caps (Internal.Setting.delay h) v.toNat inside clean run
    wP foundP slashedP
  have finalizedNat := UInt64.le_iff_toNat_le.mp finalized
  omega

/-- Under the guard, the window from the finalized epoch through R's horizon is under half a vector.

It is the short window of the guard, read at R's horizon. -/
theorem depthFin_lt_half (h : Setting config checks g split fin pulled anc counted V) :
    (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, short, _⟩ := id h.guard.1
  change (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat + 2 <
    preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 at short
  omega

/-- A state before the last step of a run leads to the first state of that step. -/
private theorem prefix_leads {x m n : ForkedBeaconState preset} (pre : Run config checks x m)
    (step : Step config checks m n) {m1 n1 : ForkedBeaconState preset}
    (before : Run config checks x m1) (step1 : Step config checks m1 n1)
    (after : Run config checks n1 n) (cut : (before.snoc step1).append after = pre.snoc step) :
    Nonempty (Run config checks m1 m) := by
  cases after with
  | nil =>
    obtain ⟨rfl, -, -⟩ := Run.snoc.inj cut
    exact ⟨Run.nil⟩
  | snoc rest step2 =>
    obtain ⟨rfl, -, -⟩ := Run.snoc.inj cut
    exact ⟨(Run.nil.snoc step1).append rest⟩

/-- A key unslashed at `c` and slashed at a later state is withdrawable a vector past `fin`. -/
private theorem slashed_withdrawable_vector
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A key `v`.
    (v : ValidatorIndex)
    -- A run goes from the finalized state to a state `c`.
    {c : BeaconState preset fork} (toC : Run config checks ⟨fork, fin⟩ ⟨fork, c⟩)
    -- The key `v` is a position of the registry of `c`.
    (inside : v.toNat < c.validators.data.size)
    -- The key `v` is unslashed at `c`.
    (clean : ∀ u, c.validators.data[v.toNat]? = some u → u.slashed = false)
    -- A run goes from `c` to a state `a`.
    {a : ForkedBeaconState preset} (run : Run config checks ⟨fork, c⟩ a)
    -- The key's record at `a` is `u`.
    (u : Validator) (foundU : a.state.validators.data[v.toNat]? = some u)
    -- The record `u` is slashed.
    (flag : u.slashed = true) :
    -- Its withdrawable epoch is at least the finalized epoch plus the slashings vector length.
    (getCurrentEpoch fin).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      u.withdrawableEpoch.toNat := by
  -- The finalized epoch is at most the epoch of `c`.
  have finC := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toC.chainSteps)
  -- The key is slashed after `c`, so it is withdrawable a slashings vector past that epoch.
  have lower := withdrawable_of_clean_run h.caps (Internal.Setting.delay h) v.toNat inside clean run
    u foundU flag
  simp only at finC
  omega

/-- A key unslashed at `c` and slashed at a later state is withdrawable beyond R's horizon. -/
private theorem slashed_beyond_horizon
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A key `v`.
    (v : ValidatorIndex)
    -- A run goes from the finalized state to a state `c`.
    {c : BeaconState preset fork} (toC : Run config checks ⟨fork, fin⟩ ⟨fork, c⟩)
    -- The key `v` is a position of the registry of `c`.
    (inside : v.toNat < c.validators.data.size)
    -- The key `v` is unslashed at `c`.
    (clean : ∀ u, c.validators.data[v.toNat]? = some u → u.slashed = false)
    -- A run goes from `c` to a state `a`.
    {a : ForkedBeaconState preset} (run : Run config checks ⟨fork, c⟩ a)
    -- The key's record at `a` is `u`.
    (u : Validator) (foundU : a.state.validators.data[v.toNat]? = some u)
    -- The record `u` is slashed.
    (flag : u.slashed = true) :
    -- Its withdrawable epoch is after the epoch that follows R's.
    (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat := by
  -- The guard keeps the window from the finalized epoch through R's horizon under half a vector.
  have := slashed_withdrawable_vector h v toC inside clean run u foundU flag
  have half := Internal.depthFin_lt_half h
  omega

/-- If an unslashed key is not withdrawable by R's next epoch, its exit plus the delay is later.

Its withdrawable epoch is its exit plus the delay, or both are unset. -/
theorem late_of_withdrawable (h : Setting config checks g split fin pulled anc counted V)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (i : ℕ) (w : Validator)
    (found : pulled.validators.data[i]? = some w) (clean : w.slashed = false)
    (beyond : (getCurrentEpoch pulled).toNat + 1 < w.withdrawableEpoch.toNat) :
    (getCurrentEpoch pulled).toNat + 1 <
      w.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  obtain ⟨shared⟩ := h.toFin
  have far := getCurrentEpoch_succ_lt_farFuture h.twoSlots pulled
  rcases Run.withdrawable_eq_exit_delay (shared.append (fromFin.append tail)) h.genesis
      (h.beforePq) i w found
    clean with ⟨exitFar, -⟩ | eq
  · have := congrArg UInt64.toNat exitFar
    have farEq : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  · omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The floor of a key slashed at R, from a state of R's run, across the step that slashes it. -/
theorem slash_floor_across
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    (v : ValidatorIndex) {c : BeaconState preset fork}
    -- A run goes from the finalized state to a state `c`.
    (toC : Run config checks ⟨fork, fin⟩ ⟨fork, c⟩)
    -- The key is in the registry at `c`.
    (inside : v.toNat < c.validators.data.size)
    -- The key is unslashed at `c`.
    (clean : ∀ u, c.validators.data[v.toNat]? = some u → u.slashed = false)
    -- R holds `wP` at position `v`.
    (wP : Validator) (foundP : pulled.validators.data[v.toNat]? = some wP)
    -- That validator is slashed in R.
    (slashedP : wP.slashed = true)
    -- The pin counts the key as slashed on R's branch.
    (rb : (pinTerms config pulled anc fin).slashedRB v.toNat = true)
    -- The floor starts at a state `zs` reached from `c`, where the key may already be slashed.
    {zs : BeaconState preset fork} (pre : Run config checks ⟨fork, c⟩ ⟨fork, zs⟩)
    -- The run `rest` goes from `zs` to R.
    (rest : Run config checks ⟨fork, zs⟩ ⟨fork, pulled⟩)
    {evs : List (BalanceEvent preset)}
    -- The balance events of `rest`, for steps starting by R's epoch plus one, are `evs`.
    (ev : rest.balanceEvents (getCurrentEpoch pulled).toNat = .ok evs) :
    -- The floor is the smaller of the key's balance at `zs` and its cap there.
    min (actualBalanceAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat)
        (PinTerms.capAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat) ≤
      -- It is at most R's balance plus the run's debits and the slashing penalty below.
      actualBalanceAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat +
        -- The debits are the penalties and the sync penalties of `evs`.
        (evs.map (penaltyDebit v.toNat)).sum + (evs.map (Internal.syncDebit v.toNat)).sum +
        -- The partial withdrawals that `evs` pay to the key are added.
        (evs.map (floorPartialDebit v)).sum +
          -- The floor also allows for the initial slashing penalty at the cap.
          Internal.slashW (pinTerms config pulled anc fin) v.toNat := by
  -- The run from the state splits at the step that slashes the key.
  -- Before the step the key is unslashed.
  -- Its withdrawable epoch is then beyond the epoch of that step.
  -- After it the key is slashed, so its withdrawable epoch is beyond R's horizon.
  classical
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨uB, foundB⟩ : ∃ uB, c.validators.data[v.toNat]? = some uB :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  have cleanB : uB.slashed = false := clean uB foundB
  have finC := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toC.chainSteps)
  obtain ⟨val, foundZ⟩ : ∃ val, zs.validators.data[v.toNat]? = some val :=
    ⟨_, Array.getElem?_eq_getElem
      (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))⟩
  -- the cap of the voter at the state is the cap that the floor reads
  have atZ : PinTerms.capAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat =
      (maxEffectiveBalanceAtFork preset fork val).toNat := by
    simp [PinTerms.capAt, foundZ]
  have topDiv : PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat /
      (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ≤
      Internal.slashW (pinTerms config pulled anc fin) v.toNat := by
    have hW : Internal.slashW (pinTerms config pulled anc fin) v.toNat =
        PinTerms.slashPenaltyAt preset fork := by
      simp [Internal.slashW, rb, Internal.slashPenalty_eq]
    rw [hW, PinTerms.slashPenaltyAt]
    refine Nat.div_le_div_right ?_
    -- Before Electra every key's cap is the maximum effective balance.
    by_cases atElectra : .pectra ≤ fork
    · rw [ite_eq_left atElectra]
      exact Internal.capAt_le_capMax h.caps v.toNat
    · rw [ite_eq_right atElectra]
      cases found : pulled.validators.data[v.toNat]? with
      | none => simp [PinTerms.capAt, found]
      | some w => exact (Internal.capAt_of_found_pre
          (z := (⟨fork, pulled⟩ : ForkedBeaconState preset)) (Nat.lt_of_not_le atElectra)
          found).le
  -- the floor of a slashed key from a state to R
  have slashedTail : ∀ {a : BeaconState preset fork}
      (runA : Run config checks ⟨fork, c⟩ ⟨fork, a⟩)
      (restA : Run config checks ⟨fork, a⟩ ⟨fork, pulled⟩) {evsA : List (BalanceEvent preset)},
      restA.balanceEvents (getCurrentEpoch pulled).toNat = .ok evsA → ∀ ua : Validator,
      a.validators.data[v.toNat]? = some ua → ua.slashed = true →
      min (actualBalanceAt (⟨fork, a⟩ : ForkedBeaconState preset) v.toNat)
          (PinTerms.capAt (⟨fork, a⟩ : ForkedBeaconState preset) v.toNat) ≤
        actualBalanceAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat +
          (evsA.map (penaltyDebit v.toNat)).sum + (evsA.map (Internal.syncDebit v.toNat)).sum +
          (evsA.map (floorPartialDebit v)).sum := by
    intro a runA restA evsA evA ua foundA flagA
    have floor := Internal.slashed_floor h (toC.append runA) (e := pulled) (Nat.le_succ _)
        restA
      (getCurrentEpoch pulled).toNat (Nat.le_succ _) evA v ua foundA
      (fun flag => slashed_withdrawable_vector h v toC inside clean runA
        ua foundA flag)
      (PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat)
      (Internal.path_le_cap_pulled h (toC.append runA) restA .nil v.toNat)
      (fun before step after _ _ _ => .inr fun u foundU => by
        obtain ⟨w', foundW', flagW'⟩ := before.slashedPersistence v.toNat ua foundA flagA
        have same := Option.some.inj (foundW'.symm.trans foundU)
        exact slashed_beyond_horizon h v toC inside clean (runA.append before) u foundU
          (same ▸ flagW'))
    have capEq : PinTerms.capAt (⟨fork, a⟩ : ForkedBeaconState preset) v.toNat =
        (maxEffectiveBalanceAtFork preset fork ua).toNat := by
      simp [PinTerms.capAt, foundA]
    rw [ite_eq_left flagA] at floor
    omega
  by_cases startSlashed : val.slashed = true
  · -- the key is slashed already at the state
    have := slashedTail pre rest ev val foundZ startSlashed
    omega
  · have cleanZ : val.slashed = false := by simpa using startSlashed
    -- the run splits at the step that slashes the key
    obtain ⟨m, n, pre', step, post, split', notYet, arrived⟩ := Run.split_at_flip rest
      (fun z => ∃ w, z.state.validators.data[v.toNat]? = some w ∧ w.slashed = true)
      (fun hx => by
        obtain ⟨w, found, flag⟩ := hx
        have found' : zs.validators.data[v.toNat]? = some w := found
        rw [foundZ] at found'
        cases found'
        simp [cleanZ] at flag)
      ⟨wP, foundP, slashedP⟩
    subst split'
    have forkM : m.fork = fork :=
      Internal.fork_eq_of_run pre' ((Run.nil.snoc step).append post) (Nat.le_refl _)
    have forkN : n.fork = fork := Internal.fork_eq_of_run (pre'.snoc step) post (Nat.le_refl _)
    obtain ⟨mf, mS⟩ := m
    obtain ⟨nf, nS⟩ := n
    have forkM' : fork = mf := forkM.symm
    have forkN' : fork = nf := forkN.symm
    subst forkM'
    subst forkN'
    obtain ⟨valM, foundM⟩ : ∃ valM, mS.validators.data[v.toNat]? = some valM :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le
        (Array.getElem?_eq_some_iff.mp foundZ).1 (registryGrows_of_chainSteps pre'.chainSteps))⟩
    have cleanM : valM.slashed = false := by
      by_contra flag
      exact notYet ⟨valM, foundM, by simpa using flag⟩
    obtain ⟨valN, foundN, slashedN⟩ := arrived
    have flagM : (slashedFlagAt mS v.toNat).getD false = false := by
      simp [slashedFlagAt, foundM, cleanM]
    have flagN : (slashedFlagAt nS v.toNat).getD false = true := by
      simp [slashedFlagAt, foundN, slashedN]
    -- the slashing step is a block, so it stays in its epoch
    have sameEpoch : (getCurrentEpoch nS).toNat = (getCurrentEpoch mS).toNat :=
      Step.slash_same_epoch step v.toNat flagM flagN
    have nearN : (getCurrentEpoch nS).toNat ≤ (getCurrentEpoch pulled).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    -- the key is not yet withdrawable when the step slashes it
    have slashable : (getCurrentEpoch mS).toNat < valM.withdrawableEpoch.toNat :=
      Internal.newly_slashed_unwithdrawable h.genesis h.caps (shared.append (toC.append (pre.append
        pre')))
        step
        foundM foundN cleanM slashedN
    -- before the step the key is withdrawable beyond the epoch of the step
    have wide : ∀ {m1 : ForkedBeaconState preset} (toM1 : Run config checks ⟨fork, c⟩ m1)
        (toM : Run config checks m1 ⟨fork, mS⟩) (u : Validator),
        m1.state.validators.data[v.toNat]? = some u →
        (getCurrentEpoch mS).toNat - 1 + 1 < u.withdrawableEpoch.toNat := by
      intro m1 toM1 toM u foundU
      have low : m1.fork < .pq :=
        Nat.lt_of_le_of_lt (fork_le_of_chainSteps toM.chainSteps) (h.beforePq)
      have reach : (getCurrentEpoch mS).toNat ≤ (getCurrentEpoch pulled).toNat := by omega
      by_cases flag : u.slashed = true
      · have := slashed_beyond_horizon h v toC inside clean toM1 u
          foundU flag
        omega
      · have clean : u.slashed = false := by simpa using flag
        have farBound := getCurrentEpoch_succ_lt_farFuture h.twoSlots pulled
        rcases (shared.append (toC.append toM1)).withdrawable_eq_exit_delay h.genesis
            low v.toNat u foundU clean with ⟨-, far⟩ | eqW
        · rw [far]
          omega
        · by_cases assigned : u.exitEpoch = FAR_FUTURE_EPOCH
          · rw [assigned] at eqW
            omega
          · obtain ⟨mm, foundMM, life⟩ :=
              (toM.registryLifecycle (.inl (h.beforePq))).validators v.toNat u
                foundU
            have mmEq : mm = valM := Option.some.inj (foundMM.symm.trans foundM)
            have exM : valM.exitEpoch = u.exitEpoch := by
              rw [← mmEq]
              exact life.exitEpoch assigned
            rcases (shared.append (toC.append (pre.append pre'))).withdrawable_eq_exit_delay
                h.genesis (h.beforePq) v.toNat valM foundM cleanM with
              ⟨farM, -⟩ | exactM
            · exact absurd (exM.symm.trans farM) assigned
            · have lower := (shared.append (toC.append toM1)).exit_withdrawable_delay h.genesis
                (absurd · (Nat.not_le_of_lt low)) v.toNat u foundU
                assigned
              have gap := (shared.append (toC.append toM1)).exit_activation_gap h.genesis
                low v.toNat u foundU assigned
              have delayPos := (Internal.Setting.delay h)
              rw [exM] at exactM
              omega
    -- the floor of the run up to the slashed state
    obtain ⟨evs1, ok1⟩ := (pre'.snoc step).balanceEvents_ok_any_fork
      ((getCurrentEpoch mS).toNat - 1)
    obtain ⟨evs2, ok2⟩ := post.balanceEvents_ok_any_fork (getCurrentEpoch pulled).toNat
    have ok1' : (pre'.snoc step).balanceEvents (getCurrentEpoch pulled).toNat = .ok evs1 := by
      rw [balanceEvents_eq_of_endpoint_le (pre'.snoc step)
        (localHigh := (getCurrentEpoch mS).toNat - 1) (by simp only; omega)
        (by simp only; omega)]
      exact ok1
    have evEq : evs = evs1 ++ evs2 :=
      Except.ok.inj (ev.symm.trans (balanceEvents_append (pre'.snoc step) post _ ok1' ok2))
    have floor1 := Internal.slashed_floor h (toC.append pre) (e := nS) (by omega)
        (pre'.snoc step)
      ((getCurrentEpoch mS).toNat - 1) (by omega) ok1 v val foundZ
      (fun flag => absurd flag startSlashed)
      (PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat)
      (Internal.path_le_cap_pulled h (toC.append pre) (pre'.snoc step) post v.toNat)
      (fun before step1 after1 cutB _ _ => .inr fun u foundU => by
        obtain ⟨toM⟩ := prefix_leads pre' step before step1 after1 cutB
        exact wide (pre.append before) toM u foundU)
    rw [ite_eq_right startSlashed] at floor1
    have floor2 := slashedTail (pre.append (pre'.snoc step)) post ok2 valN foundN slashedN
    have capMono := Internal.cap_le_cap_of_run h.caps (pre'.snoc step) v.toNat
    rw [atZ] at capMono
    rw [evEq]
    simp only [List.map_append, List.sum_append] at floor1 floor2 ⊢
    rw [atZ]
    omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The floor of a key unslashed at `c` at each state of R's run from `c`. -/
theorem voter_floorAt
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to R.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (v : ValidatorIndex)
    {c : BeaconState preset fork}
    -- A run goes from the finalized state to a state `c`.
    (toC : Run config checks ⟨fork, fin⟩ ⟨fork, c⟩)
    -- The run `rest` goes from `c` to R.
    (rest : Run config checks ⟨fork, c⟩ ⟨fork, pulled⟩)
    -- The run from `c` is the rest of the run from the finalized state to R's, cut at `c`.
    (cutC : toC.append rest = fromFin.append tail)
    -- The key is unslashed at `c`.
    (clean : ∀ u, c.validators.data[v.toNat]? = some u → u.slashed = false)
    -- A key slashed on R is not withdrawable until at least a slashings vector past finality.
    (slashedLate : ∀ w, pulled.validators.data[v.toNat]? = some w → w.slashed = true →
      anc.finalizedCheckpoint.epoch.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        w.withdrawableEpoch.toNat)
    -- The key is in the registry at `c`.
    (inside : v.toNat < c.validators.data.size)
    -- If R holds the key unslashed, its exit is late for the whole run, as for a finalized key.
    (late : ∀ w, pulled.validators.data[v.toNat]? = some w → w.slashed = false →
      -- R's epoch plus one is less than the exit epoch plus the minimum withdrawability delay.
      (getCurrentEpoch pulled).toNat + 1 <
        w.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Cut `rest` at a state `zs` into a run `pre` and a run `after`.
    ∀ {zs : BeaconState preset fork} (pre : Run config checks ⟨fork, c⟩ ⟨fork, zs⟩)
    (after : Run config checks ⟨fork, zs⟩ ⟨fork, pulled⟩), pre.append after = rest →
    -- Take a list of balance events `evs`.
    ∀ {evs : List (BalanceEvent preset)},
    -- The balance events of `after`, for steps starting by R's epoch plus one, are `evs`.
    after.balanceEvents (getCurrentEpoch pulled).toNat = .ok evs →
    -- The floor starts from the smaller of the voter's balance there and its cap there.
    min (actualBalanceAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat)
        -- The cap there is the cap at R if frozen, and less if the voter compounds on R.
        (PinTerms.capAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat) ≤
      -- It is at most R's balance, plus the debits of `evs` and the slack of a slashing on R.
      actualBalanceAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat +
        -- The debits are the penalties and the sync penalties of `evs`.
        (evs.map (penaltyDebit v.toNat)).sum + (evs.map (Internal.syncDebit v.toNat)).sum +
        -- The partial withdrawals that `evs` pay to the key are added.
        (evs.map (floorPartialDebit v)).sum +
          -- A voter slashed on R's branch adds the largest cap's initial penalty; others add zero.
          Internal.slashW (pinTerms config pulled anc fin) v.toNat := by
  classical
  have calledNat := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have laterNat := UInt64.le_iff_toNat_le.mp h.later
  -- the key's records at the four states
  have sizeC := registryGrows_of_chainSteps rest.chainSteps
  obtain ⟨uB, foundB⟩ : ∃ uB, c.validators.data[v.toNat]? = some uB :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨wP, foundP⟩ : ∃ wP, pulled.validators.data[v.toNat]? = some wP :=
    ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside sizeC)⟩
  -- a record that is unslashed is the unslashed record at its index
  have only : ∀ {s : BeaconState preset fork} {u : Validator},
      s.validators.data[v.toNat]? = some u → u.slashed = false →
      ∀ w, s.validators.data[v.toNat]? = some w → w.slashed = false :=
    fun fu cu w fw => by
      rw [fu] at fw
      cases fw
      exact cu
  have cleanB : uB.slashed = false := clean uB foundB
  have finC := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toC.chainSteps)
  intro zs pre after cut' evs ev
  have cut : (toC.append pre).append after = fromFin.append tail := by
    rw [← Run.append_assoc, cut', cutC]
  obtain ⟨val, foundZ⟩ : ∃ val, zs.validators.data[v.toNat]? = some val :=
    ⟨_, Array.getElem?_eq_getElem
      (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))⟩
  -- the cap of the voter at the state is the cap that the floor reads
  have atZ : PinTerms.capAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat =
      (maxEffectiveBalanceAtFork preset fork val).toNat := by
    simp [PinTerms.capAt, foundZ]
  by_cases slashedP : wP.slashed = true
  · -- slashed on R after the split: the pin counts it, and `slashW` holds its slack
    have rb : (pinTerms config pulled anc fin).slashedRB v.toNat = true :=
      Internal.slashedRB_of_withdrawable config pulled anc fin foundP slashedP
        (slashedLate wP foundP slashedP)
    exact Internal.slash_floor_across h v toC inside (fun u fu => only foundB cleanB u fu)
        wP foundP
      slashedP rb pre after ev
  · have cleanP : wP.slashed = false := by simpa using slashedP
    have lateP := late wP foundP cleanP
    have retainedZ : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, zs⟩ m)
        (step : Step config checks m n) (later : Run config checks n ⟨fork, pulled⟩),
        (before.snoc step).append later = after → ∀ w,
        n.state.validators.data[v.toNat]? = some w →
        ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
          ∀ u, m.state.validators.data[v.toNat]? = some u →
            (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat) :=
      fun before step later cutB w foundW =>
        Internal.retained_of_exit h fromFin tail (getCurrentEpoch pulled).toNat (Nat.le_refl _) v
          foundP
          lateP ((toC.append pre).append before) step later
          (by
            rw [← cut, ← cutB]
            exact (Run.append_assoc (toC.append pre) (before.snoc step) later).symm)
          w foundW
    have floor := Internal.key_floorR_from h (toC.append pre) after
        (getCurrentEpoch pulled).toNat
      (Nat.le_succ _) ev v
      val foundZ
      (fun w fw => by
        rw [← Option.some.inj (foundP.symm.trans fw)]
        exact cleanP)
      retainedZ
    rw [atZ]
    omega

/-- The effective-balance ceiling covers the key's finalized effective balance. -/
theorem effective_fin_le_ebUp (i : ℕ) :
    effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i ≤
      (pinTerms config pulled anc fin).ebUp i := by
  rw [Internal.ebUp_eq config pulled anc fin i _ rfl]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The floor of a key slashed at the finalized state, from a state of a run to R. -/
theorem slash_floor_from_slashed
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A key `v`.
    (v : ValidatorIndex)
    -- The key `v` is a position of the finalized registry.
    (inFin : v.toNat < fin.validators.data.size)
    -- The key `v` is slashed at the finalized state.
    (slashedFin : ∀ u, fin.validators.data[v.toNat]? = some u → u.slashed = true)
    -- The key's record at R is `wP`.
    (wP : Validator) (foundP : pulled.validators.data[v.toNat]? = some wP)
    -- Its withdrawable epoch at R is at least a slashings vector past the finalized epoch.
    (frozen : (getCurrentEpoch fin).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      wP.withdrawableEpoch.toNat)
    -- Its withdrawable epoch at R is after the epoch that follows R's.
    (late : (getCurrentEpoch pulled).toNat + 1 < wP.withdrawableEpoch.toNat)
    -- A run goes from the finalized state to a state `zs`.
    {zs : BeaconState preset fork} (r1 : Run config checks ⟨fork, fin⟩ ⟨fork, zs⟩)
    -- A run goes from `zs` to R.
    (r2 : Run config checks ⟨fork, zs⟩ ⟨fork, pulled⟩)
    -- The balance events of that run.
    {evs : List (BalanceEvent preset)}
    -- That run records `evs` for its steps that start by the epoch after R's.
    (ev : r2.balanceEvents (getCurrentEpoch pulled).toNat = .ok evs) :
    -- The balance of `v` at `zs`, capped at its cap there, is at most the bound below.
    min (actualBalanceAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat)
        (PinTerms.capAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat) ≤
      -- The bound is its balance at R plus its penalties, sync debits and partial debits.
      actualBalanceAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat +
        (evs.map (penaltyDebit v.toNat)).sum + (evs.map (Internal.syncDebit v.toNat)).sum +
        (evs.map (floorPartialDebit v)).sum := by
  classical
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨uF, foundF⟩ : ∃ uF, fin.validators.data[v.toNat]? = some uF :=
    ⟨_, Array.getElem?_eq_getElem inFin⟩
  obtain ⟨val, foundZ, slashedZ⟩ := r1.slashedPersistence v.toNat uF foundF (slashedFin uF foundF)
  have assigned : val.exitEpoch ≠ FAR_FUTURE_EPOCH :=
    run_slashed_exit_assigned (shared.append r1) h.genesis h.caps (Internal.Setting.delay h) v.toNat
        val foundZ slashedZ
  -- The key keeps its withdrawable epoch along every run, once it is slashed.
  have kept := r2.slashed_withdrawable_eq h.caps
    v.toNat val wP foundZ foundP slashedZ assigned
  have capEq : PinTerms.capAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat =
      (maxEffectiveBalanceAtFork preset fork val).toNat := by
    simp [PinTerms.capAt, foundZ]
  -- The floor at each state needs no further allowance for slashing.
  have floor := Internal.slashed_floor h r1 (e := pulled) (Nat.le_succ _) r2
    (getCurrentEpoch pulled).toNat (Nat.le_succ _) ev v val foundZ
    (fun _ => by
      have := frozen
      rw [kept.2] at this
      exact this)
    (PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat)
    (Internal.path_le_cap_pulled h r1 r2 .nil v.toNat)
    (fun before step after _ _ _ => .inr fun u foundU => by
      have keptU := before.slashed_withdrawable_eq h.caps
        v.toNat val u foundZ foundU slashedZ assigned
      have lateW := late
      rw [kept.2] at lateW
      rw [keptU.2]
      exact lateW)
  rw [ite_eq_left slashedZ] at floor
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A finalized key slashed at the split keeps its effective balance in its envelope on R's run. -/
theorem kc_envelope
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to R.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    {eventsF events : List (BalanceEvent preset)}
    -- The balance events of the shared run, by R's epoch plus one, are `eventsF`.
    (replayedF : fromFin.balanceEvents (getCurrentEpoch pulled).toNat = .ok eventsF)
    -- The balance events of R's run, by R's epoch plus one, are `events`.
    (replayed : tail.balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- The key `v` is a position of the finalized registry.
    (v : ValidatorIndex) (inFin : v.toNat < fin.validators.data.size)
    -- The split holds the key slashed.
    (slashedSplit : ∃ u, split.validators.data[v.toNat]? = some u ∧ u.slashed = true)
    -- The pin counts the key as slashed on R's branch.
    (rb : (pinTerms config pulled anc fin).slashedRB v.toNat = true)
    -- At R its withdrawable epoch is at least `EPOCHS_PER_SLASHINGS_VECTOR` past the finalized one.
    (frozen : ∀ w, pulled.validators.data[v.toNat]? = some w →
      (getCurrentEpoch fin).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        w.withdrawableEpoch.toNat)
    -- Its withdrawable epoch at R is also later than R's epoch plus one.
    (late : ∀ w, pulled.validators.data[v.toNat]? = some w →
      (getCurrentEpoch pulled).toNat + 1 < w.withdrawableEpoch.toNat) :
    -- At each state from the finalized state to R, its effective balance is at most the bound.
    ∀ z ∈ (fromFin.append tail).balancePath, effectiveAt z v.toNat ≤
      -- The bound is the reserve's ceiling plus the whole increments of its sync debits and slack.
      (pinTerms config pulled anc fin).ebUp v.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        ((Internal.syncD eventsF v.toNat + Internal.syncD events v.toNat +
            Internal.slashW (pinTerms config pulled anc fin) v.toNat) /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  -- The floor starts at the finalized state.
  --
  -- A key slashed at the finalized state keeps its withdrawable epoch along every run.
  --
  -- The floor at each state needs no further allowance for slashing.
  --
  -- That actual-balance floor gives a lower bound on effective balance.
  classical
  obtain ⟨toPulled⟩ := h.toPulled
  obtain ⟨uF, foundF⟩ : ∃ uF, fin.validators.data[v.toNat]? = some uF :=
    ⟨_, Array.getElem?_eq_getElem inFin⟩
  obtain ⟨uS, foundS, flagS⟩ := slashedSplit
  obtain ⟨wP, foundP, slashedP⟩ := toPulled.slashedPersistence v.toNat uS foundS flagS
  have floorAt : ∀ {zs : BeaconState preset fork}
      (pre : Run config checks ⟨fork, fin⟩ ⟨fork, zs⟩)
      (rest : Run config checks ⟨fork, zs⟩ ⟨fork, pulled⟩),
      pre.append rest = fromFin.append tail → ∀ {evs : List (BalanceEvent preset)},
      rest.balanceEvents (getCurrentEpoch pulled).toNat = .ok evs →
      min (actualBalanceAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat)
          (PinTerms.capAt (⟨fork, zs⟩ : ForkedBeaconState preset) v.toNat) ≤
        actualBalanceAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat +
          (evs.map (penaltyDebit v.toNat)).sum + (evs.map (Internal.syncDebit v.toNat)).sum +
          (evs.map (floorPartialDebit v)).sum +
            Internal.slashW (pinTerms config pulled anc fin) v.toNat := by
    intro zs pre rest _ evs ev
    by_cases cleanF : uF.slashed = false
    · exact Internal.slash_floor_across h v Run.nil inFin (fun u fu => by
        rw [← Option.some.inj (foundF.symm.trans fu)]
        exact cleanF) wP foundP slashedP rb pre rest ev
    · -- slashed at the finalized state, so slashed at every state of the run
      have slashedF : uF.slashed = true := by simpa using cleanF
      have := Internal.slash_floor_from_slashed h v inFin (fun u fu => by
        rw [← Option.some.inj (foundF.symm.trans fu)]
        exact slashedF) wP foundP (frozen wP foundP) (late wP foundP) pre rest ev
      omega
  exact Internal.prefix_envelope h fromFin tail (getCurrentEpoch pulled).toNat
      (Nat.le_succ _)
    replayedF
    replayed v Run.nil (fromFin.append tail) (Run.nil_append (fromFin.append tail)) inFin
    (Internal.slashW (pinTerms config pulled anc fin) v.toNat)
    (Or.inl ⟨Internal.effective_fin_le_ebUp v.toNat, Nat.le_refl _⟩) floorAt

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The effective balance of a key unslashed at `c` at each state of R's run from `c`. -/
theorem envelope_of_voter
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to R.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    {eventsF events : List (BalanceEvent preset)}
    -- The balance events of the shared run, by R's epoch plus one, are `eventsF`.
    (replayedF : fromFin.balanceEvents (getCurrentEpoch pulled).toNat = .ok eventsF)
    -- The balance events of R's run, by R's epoch plus one, are `events`.
    (replayed : tail.balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    (v : ValidatorIndex)
    {c : BeaconState preset fork}
    -- A run goes from the finalized state to a state `c`.
    (toC : Run config checks ⟨fork, fin⟩ ⟨fork, c⟩)
    -- The run `rest` goes from `c` to R.
    (rest : Run config checks ⟨fork, c⟩ ⟨fork, pulled⟩)
    -- The run from `c` is the rest of the run from the finalized state to R's, cut at `c`.
    (cutC : toC.append rest = fromFin.append tail)
    -- The key is unslashed at `c`.
    (clean : ∀ u, c.validators.data[v.toNat]? = some u → u.slashed = false)
    -- A key slashed on R is not withdrawable until at least a slashings vector past finality.
    (slashedLate : ∀ w, pulled.validators.data[v.toNat]? = some w → w.slashed = true →
      anc.finalizedCheckpoint.epoch.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        w.withdrawableEpoch.toNat)
    -- The key is in the registry at `c`.
    (inside : v.toNat < c.validators.data.size)
    -- At `c` the key's effective balance is at most the reserve's ceiling.
    (start : (effectiveAt (⟨fork, c⟩ : ForkedBeaconState preset) v.toNat ≤
        (pinTerms config pulled anc fin).ebUp v.toNat ∧
        -- It is also at most its effective balance at the finalized state.
        effectiveAt (⟨fork, c⟩ : ForkedBeaconState preset) v.toNat ≤ balanceAt fin v.toNat) ∨
      -- The key may instead start within the floor of its balance at `c`.
      effectiveAt (⟨fork, c⟩ : ForkedBeaconState preset) v.toNat ≤
        actualBalanceAt (⟨fork, c⟩ : ForkedBeaconState preset) v.toNat -
          actualBalanceAt (⟨fork, c⟩ : ForkedBeaconState preset) v.toNat %
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- If R holds the key unslashed, its exit is late for the whole run, as for a finalized key.
    (late : ∀ w, pulled.validators.data[v.toNat]? = some w → w.slashed = false →
      -- R's epoch plus one is less than the exit epoch plus the minimum withdrawability delay.
      (getCurrentEpoch pulled).toNat + 1 <
        w.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- At each state of `rest`, its effective balance is at most the bound below.
    ∀ z ∈ rest.balancePath, effectiveAt z v.toNat ≤
      -- The bound is the reserve's ceiling plus the allowed increments.
      (pinTerms config pulled anc fin).ebUp v.toNat +
        -- The increments are the whole ones of its sync debits and its slashing slack.
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          ((Internal.syncD eventsF v.toNat + Internal.syncD events v.toNat +
              Internal.slashW (pinTerms config pulled anc fin) v.toNat) /
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  -- The actual-balance floor holds at each state of that run.
  --
  -- It gives a lower bound on effective balance.
  exact Internal.prefix_envelope h fromFin tail (getCurrentEpoch pulled).toNat
      (Nat.le_succ _)
    replayedF
    replayed v toC rest cutC inside (Internal.slashW (pinTerms config pulled anc fin) v.toNat) start
    (Internal.voter_floorAt h fromFin tail v toC rest cutC clean slashedLate inside late)

/-- The branch slashing count bounds the number of charged slashings in any set of keys. -/
theorem slashedRB_card_le (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) (W : Finset ValidatorIndex) :
    (W.filter fun v => (pinTerms config state ancestor finalizedState).slashedRB v.toNat =
      true).card ≤ (pinTerms config state ancestor finalizedState).slashedR := by
  classical
  -- A slashed key counts at least once, for it drops at least one increment.
  have unit : 1 ≤ (pinTerms config state ancestor finalizedState).slashUnits := by
    rw [Internal.slashUnits_eq]
    exact le_max_left _ _
  rw [Internal.slashedR_eq]
  refine le_trans (Finset.card_le_card_of_injOn UInt64.toNat (fun v member => ?_)
    (fun a _ b _ same => UInt64.toNat_inj.mp same)) (Nat.le_mul_of_pos_left _ unit)
  obtain ⟨_, flag⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (slashedRB_lt config state ancestor
    finalizedState flag), flag⟩

/-- The keys slashed on this branch after the finalized epoch cost their slashing units, once. -/
theorem slashR_le (config : Config)
    (state ancestor finalizedState : BeaconState preset fork)
    (W : Finset ValidatorIndex) :
    ∑ v ∈ W, Internal.slashR (pinTerms config state ancestor finalizedState) v.toNat ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (pinTerms config state ancestor finalizedState).slashedR := by
  classical
  have sum : ∑ v ∈ W, Internal.slashR (pinTerms config state ancestor finalizedState) v.toNat =
      ∑ v ∈ W.filter (fun v => (pinTerms config state ancestor finalizedState).slashedRB v.toNat
        = true), (pinTerms config state ancestor finalizedState).slashUnits *
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rw [Finset.sum_filter]
    rfl
  -- The keys of the set inject into the positions, where the branch count reads them.
  have card : (W.filter fun v => (pinTerms config state ancestor finalizedState).slashedRB v.toNat
      = true).card ≤ ((pinTerms config state ancestor finalizedState).positions.filter fun i =>
        (pinTerms config state ancestor finalizedState).slashedRB i = true).card := by
    refine Finset.card_le_card_of_injOn UInt64.toNat (fun v member => ?_)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)
    obtain ⟨_, flag⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (slashedRB_lt config state ancestor
      finalizedState flag), flag⟩
  rw [sum, Finset.sum_const, smul_eq_mul, Internal.slashedR_eq]
  calc _ = preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        ((pinTerms config state ancestor finalizedState).slashUnits *
          (W.filter fun v => (pinTerms config state ancestor finalizedState).slashedRB v.toNat
            = true).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card)

/-- A key that exited by the epoch of a run's start is inactive at the end of the run.

The run never raises an assigned exit epoch.

The epoch of its end is not before that of its start. -/
theorem inactive_of_exited (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (caps : CapOrder preset) {i : ℕ} {v : Validator}
    (found : x.state.validators.data[i]? = some v)
    (exited : v.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat) :
    isActiveAt y.state (getCurrentEpoch y.state) i = false := by
  have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro same
    rw [same] at exited
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have bound := (getCurrentEpoch x.state).toNat_lt_size
    simp only [UInt64.size] at bound
    exact getCurrentEpoch_ne_farFuture twoSlots x.state (UInt64.toNat_inj.mp (by omega))
  have forward := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  exact Internal.inactive_from_exit tail caps found assigned
    (UInt64.le_iff_toNat_le.mpr (Nat.le_trans exited forward))

/-- No block of a run from the finalized state has as proposer a key that exited by that state.

The key's exit is already assigned at the finalized state, so it is inactive on the whole run.

A proposer is active, which the lookahead of the run gives.

The run must end before PQ, whose upgrade exits each unregistered validator. -/
theorem exited_not_proposer (h : Setting config checks g split fin pulled anc counted V)
    {i : ℕ} {w : Validator} (foundPulled : pulled.validators.data[i]? = some w)
    (exited : w.exitEpoch.toNat ≤ (getCurrentEpoch fin).toNat)
    (u : ForkedBeaconState preset) (run : Run config checks ⟨fork, fin⟩ u) (p : ValidatorIndex)
    (early : u.fork < .pq) :
    getBeaconProposerIndex u.state = .ok p → p.toNat ≠ i := by
  intro proposer same
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨w0, foundFin, kept⟩ := Internal.exit_kept_of_le_fin h foundPulled exited
  have inactive := Internal.inactive_of_exited h.twoSlots run h.caps foundFin
    (by rw [kept]; exact exited)
  have look := Run.lookaheadActive h.facts.covers h.genesis (toFin.append run) early
  have active := look.proposer_active proposer
  rw [same, inactive] at active
  exact Bool.false_ne_true active

/-- A scan over sources that the gross credits hold is at most the gross credits. -/
theorem scan_le_gross {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) (p : BalanceSource → Bool)
    (inside : ∀ s, p s = true → s = .rewards ∨ s = .slashings ∨ s = .sync) :
    (Internal.creditScan p (fun _ => false) v high tail) ≤ Internal.grossScan v high tail := by
  have split := Internal.creditScan_or (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync))
    (fun _ => false) p (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync) && !p s)
    (fun _ => false) (fun _ => false)
    (fun s => by
      by_cases hp : p s = true
      · simp [hp, inside s hp]
      · simp [hp])
    (fun _ => rfl) (fun s ⟨first, second⟩ => by simp [first] at second)
    (fun s h => by simp at h) v high tail
  unfold Internal.grossScan
  omega

/-- A key with a sync credit over a run's replayed events has a gross credit on the run. -/
theorem syncCr_gross {x y : ForkedBeaconState preset}
    (tailC : Run config checks x y) (highC : ℕ)
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    (v : ℕ) (positive : 0 < Internal.syncCr eventsC v) : 0 < Internal.grossScan v highC tailC := by
  obtain ⟨-, sync⟩ := Internal.creditScan_bounds (∅ : Finset ValidatorIndex) UInt64.toNat
    (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ => false) highC
    (fun _ => 0) tailC replayedC (fun e _ _ => by simp)
  have bound := sync x.fork (fun s => decide (s = .sync)) (Or.inl fun s covered => by
      simp only [decide_eq_true_eq] at covered ⊢
      exact Or.inr (Or.inr covered))
    (Or.inr fun ok _ _ replayed i =>
      (Base.sum_map_ite_eq_sum_filter (fun e : BalanceEvent preset => e.source = .sync)
        (Internal.keyCredit i) _).symm.trans
        (Internal.slot_syncDebit_zero ok replayed i).2) (Nat.le_refl _) v
  have conv : Internal.syncCr eventsC v = ((eventsC.filter (·.source = .sync)).map
    (Internal.keyCredit v)).sum :=
    Base.sum_map_ite_eq_sum_filter (fun e : BalanceEvent preset => e.source = .sync)
      (Internal.keyCredit v) _
  unfold Internal.grossScan
  rw [conv] at positive
  omega

/-- A key with a sync credit over the events of the shared segment has a gross credit on a run.

The run is the shared segment followed by a tail from the split. -/
theorem syncCr_gross_shared
    {z : BeaconState preset fork} (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, z⟩) (high : ℕ)
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    (v : ℕ) (positive : 0 < Internal.syncCr eventsF v) :
    0 < Internal.grossScan v high (fromFin.append tailC) := by
  have shared := Internal.syncCr_gross fromFin high
    replayedF v
    positive
  have split := Internal.creditScan_append (fun s => decide (s = .rewards ∨ s = .slashings ∨ s =
    .sync))
    (fun _ => false) v high fromFin tailC
  unfold Internal.grossScan at shared ⊢
  omega

/-- The rounding bands of a set of keys are the band for each key with a sync debit. -/
private theorem sum_bandR (events : List (BalanceEvent preset)) (T : Finset ValidatorIndex) :
    ∑ v ∈ T, Internal.bandR events v.toNat =
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1) *
        (T.filter fun v => 0 < (events.map (Internal.syncDebit v.toNat)).sum).card := by
  classical
  simp only [Internal.bandR_eq]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Keys of R's registry newly slashed on C's branch and charged to depart there.

A key charged in the split's epoch reads the balance before the credits of `pre` that follow it.

A key charged later holds those credits in its charge, so reading them is an overpayment.

The excess charge also covers counted but inactive keys outside the voter set. -/
def chargedNewlySlashed (pulled counted split : BeaconState preset fork)
    {x y : ForkedBeaconState preset} (tailC : Run config checks x y) : Finset ValidatorIndex :=
  (newlySlashed pulled counted split).filter fun v => ∃ c ∈ tailC.departureCharges, c.index =
      v.toNat

/-- The keys of R's registry that are slashed at the split and that R's call reads as slashed.

They are the keys that the shared run slashes in its last epoch, and some before it. -/
def cutKeys (config : Config) (pulled anc fin split : BeaconState preset fork) :
    Finset ValidatorIndex :=
  ((Finset.range pulled.validators.data.size).image UInt64.ofNat).filter fun v =>
    -- None is a newly slashed key, which is unslashed at the split.
    --
    -- None is in C's quorum, since a flag set at the split persists to C.
    ((split.validators.data[v.toNat]?).map (·.slashed)).getD false = true ∧
      (pinTerms config pulled anc fin).slashedRB v.toNat = true ∧
      -- The withdrawable epoch at R is a slashing vector past the finalized state's epoch.
      --
      -- The anchor's finalized epoch can lag that of the finalized state.
      --
      -- So this leaves out a key slashed before the finalized state's epoch.
      --
      -- Its correlation penalty can fall in the window.
      ((pulled.validators.data[v.toNat]?).any fun w =>
        decide ((getCurrentEpoch fin).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat)) = true

/-- A key that exited by the finalized epoch is exited at R's record. -/
private theorem exited_of_exitBeforeFin {v : ValidatorIndex}
    (exit : (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true) :
    ∃ w, pulled.validators.data[v.toNat]? = some w ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch fin).toNat := by
  have flag : ((pulled.validators.data[v.toNat]?).any fun w =>
      decide (w.exitEpoch.toNat ≤ (getCurrentEpoch fin).toNat)) = true := exit
  cases found0 : pulled.validators.data[v.toNat]? with
  | none => simp [found0] at flag
  | some w0 =>
    simp [found0] at flag
    exact ⟨w0, rfl, flag⟩

/-- A key that C's run charges to depart has not exited by the finalized epoch.

Its exit is assigned at the finalized state, so it is assigned at the start of C's run.

The charge is of a step that starts with the exit unassigned. -/
private theorem chargedNewlySlashed_not_exited
    (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {v : ValidatorIndex}
    (member : v ∈ chargedNewlySlashed pulled counted split tailC) :
    (pinTerms config pulled anc fin).exitBeforeFin v.toNat ≠ true := by
  intro exit
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨-, c, cMember, cIndex⟩ := Finset.mem_filter.mp member
  obtain ⟨w, foundPulled, exited⟩ := exited_of_exitBeforeFin exit
  obtain ⟨u, foundFin, kept⟩ := Internal.exit_kept_of_le_fin h foundPulled exited
  have assigned : u.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    have := getCurrentEpoch_succ_lt_farFuture h.twoSlots fin
    have := congrArg UInt64.toNat (kept.symm.trans far)
    have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  obtain ⟨at_split, foundSplit, life⟩ :=
    (fromFin.registryLifecycle (Nat.lt_or_ge _ _)).validators v.toNat u foundFin
  have keptSplit := life.exitEpoch assigned
  obtain ⟨a, b, front, step, post, -, vv, w2, found, foundB, unset, set, amount, epoch⟩ :=
    tailC.departure_charge_site c cMember
  rw [cIndex] at found foundB
  obtain ⟨at_a, foundA, lifeA⟩ := (front.registryLifecycle (.inl (Nat.lt_of_le_of_lt
    (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps))
      (h.beforePq)))).validators v.toNat at_split foundSplit
  have same : at_a = vv := Option.some.inj (foundA.symm.trans found)
  have assignedSplit : at_split.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [keptSplit]
    exact assigned
  have keptA := lifeA.exitEpoch assignedSplit
  rw [same] at keptA
  exact assignedSplit (by rw [← keptA]; exact unset)

/-- A key with a proposer, whistleblower or sync credit on a run has a gross credit. -/
private theorem credit_gross {x y : ForkedBeaconState preset}
    (r : Run config checks x y) (highC : ℕ)
    {eventsP : List (BalanceEvent preset)} (replayedP : r.balanceEvents highC = .ok eventsP)
    (v : ℕ) (positive : 0 < Internal.propN r highC v + Internal.whistC r highC v + Internal.syncCr
      eventsP v) :
    0 < Internal.grossScan v highC r := by
  have prop := Internal.scan_le_gross r highC v (fun s => decide (s = .rewards))
    fun s h => by simp at h; simp [h]
  have whist := Internal.scan_le_gross r highC v (fun s => decide (s = .slashings))
    fun s h => by simp at h; simp [h]
  by_cases sync : 0 < Internal.syncCr eventsP v
  · exact Internal.syncCr_gross r highC replayedP v sync
  · unfold Internal.propN Internal.whistC at positive
    omega

/-- A key credited on `pre` is a proposer of its epoch, or holds a seat of the split's committee. -/
private theorem pre_credit_seat
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The RANDAO mixes span more than `MIN_SEED_LOOKAHEAD + 2` epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) (beforePq : fork < .pq)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A run reaches a state `b` from `g`.
    {b : BeaconState preset fork} (toB : Run config checks g ⟨fork, b⟩)
    -- The run `pre` goes from `b` to the split.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The split is in the epoch of `b`.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- The horizon of the scan.
    (highC : ℕ) :
    -- Some set `B` of positions has at most as many entries as an epoch has slots.
    ∃ B : Finset ℕ, B.card ≤ preset.SLOTS_PER_EPOCH.toNat ∧
      -- A key with gross credit on `pre` is in `B`, or in the split's current sync committee.
      ∀ i, 0 < Internal.grossScan i highC pre → i ∈ B ∨ ∃ w, split.validators.data[i]? = some w ∧
        w.pubkey ∈
          (split.currentSyncCommittee
            ⟨altair, beforePq⟩).value.pubkeys.toList := by
  -- At most one block of `pre` is proposed in each of the epoch's slots.
  have samePeriod : (getCurrentEpoch split).toNat /
      max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      (getCurrentEpoch b).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := by
    rw [sameEpoch]
  obtain ⟨B, D, cardB, -, gross, -, -, -⟩ := Internal.credited_piece genesis apart toB
    pre altair beforePq delay highC samePeriod
  refine ⟨B, ?_, fun i pos => ?_⟩
  · -- the blocks of `pre` are at most one in each slot of the epoch
    have count : pre.blockCount ≤
        ((getCurrentEpoch split).toNat + 1 - (getCurrentEpoch b).toNat) *
          preset.SLOTS_PER_EPOCH.toNat := pre.blockCount_le_epochs positive
    have one : (getCurrentEpoch split).toNat + 1 - (getCurrentEpoch b).toNat = 1 := by
      rw [sameEpoch]
      omega
    rw [one, Nat.one_mul] at count
    exact cardB.trans count
  · rcases gross i pos with inB | ⟨w, found, mem⟩
    · exact .inl inB
    · refine .inr ⟨w, found, ?_⟩
      rw [pre.currentSyncCommittee_eq_of_same_period samePeriod altair altair
        beforePq]
      exact mem

/-- Three roundings of an increment's reward are below the increment, from quotient thirty. -/
private theorem whistle_round_le (inc W : ℕ) (quotient : 30 ≤ W) (large : 3600 ≤ inc) :
    3 * ((inc + W - 1) / W) ≤ inc - 1 := by
  have le := Nat.div_mul_le_self (inc + W - 1) W
  generalize (inc + W - 1) / W = c at le ⊢
  rcases c with _ | k
  · omega
  · rw [Nat.succ_mul] at le
    have := Nat.mul_le_mul_left k quotient
    omega

/-- The bands of the classes and of the charged and cut keys fit the seats and slots, as numbers. -/
private theorem bands_arith (UP β cc SPE seats nV n4 n5 n6 nS nE nQ nB nU nK : ℕ)
    (bandUp : UP ≤ 2 * β) (ceil : 3 * cc ≤ β)
    (linear : 3 * nV + n4 + 3 * n5 + n6 + 3 * nU + nK ≤ 3 * seats) (subS : nS ≤ nU)
    (subEQ : nE + nQ ≤ nU) (cardB : nB ≤ SPE) :
    3 * (β * nV) + β * n4 + 3 * (β * n5) + β * n6 + β * nS + UP * nE + UP * (nB + nQ) +
        3 * (cc * nK) ≤ 3 * (β * (seats + SPE)) := by
  have scaled := Nat.mul_le_mul_left β linear
  have bandS := Nat.mul_le_mul_left β subS
  have bandEQ : UP * (nE + nQ) ≤ 2 * β * nU := Nat.mul_le_mul bandUp subEQ
  have bandB : UP * nB ≤ 2 * β * SPE := Nat.mul_le_mul bandUp cardB
  have bandK : 3 * cc * nK ≤ β * nK := Nat.mul_le_mul_right nK ceil
  nlinarith

/-- The cut keys are disjoint from the other classes in the sync budget. -/
theorem cut_disjoint (h : Setting config checks g split fin pulled anc counted V) :
    Disjoint (Internal.cutKeys config pulled anc fin split)
      (V ∪ stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled counted ∪
        newlySlashed pulled counted split ∪ createdSlashed counted split) := by
  -- A cut key is slashed at the split, and the flag persists to C.
  --
  -- So it is not in `V` or a quorum class.
  --
  -- It is not a newly slashed key either, which is unslashed at the split.
  --
  -- It is in the split's registry, so it is not a created slashed key.
  rw [Finset.disjoint_left]
  intro v cut member
  simp only [Internal.cutKeys, Finset.mem_filter] at cut
  obtain ⟨w, found, marked⟩ : ∃ w, split.validators.data[v.toNat]? = some w ∧ w.slashed = true := by
    cases hw : split.validators.data[v.toNat]? <;> simp_all
  obtain ⟨toCounted⟩ := h.toCounted
  obtain ⟨u, foundC, markedC⟩ := toCounted.slashedPersistence v.toNat w found marked
  have atCounted : slashedFlagAt counted v.toNat = some true := by
    simp [slashedFlagAt, foundC, markedC]
  simp only [Finset.mem_union] at member
  rcases member with ((((inV | in4) | in5) | in6) | inSC) | inCS
  · have unslashed := (h.voting v inV).2
    simp [atCounted] at unslashed
  · exact Internal.classes_unslashed (Finset.mem_union_left _ (Finset.mem_union_left _ in4))
      atCounted
  · exact Internal.classes_unslashed (pulled := pulled)
      (Finset.mem_union_left _ (Finset.mem_union_right _ in5)) atCounted
  · exact Internal.classes_unslashed (V := V) (Finset.mem_union_right _ in6) atCounted
  · simp only [newlySlashed, Finset.mem_filter] at inSC
    have fresh := inSC.2.2
    simp [slashedFlagAt, found, marked] at fresh
  · simp only [createdSlashed, Finset.mem_filter] at inCS
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega

/-- The bands of the classes, the charged newly slashed and the cut keys fit the seats and slots. -/
theorem bands_seats
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared segment runs from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to R.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- C's run goes from the split to C; `high` is R's replay horizon and `highC` is C's.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (high highC : ℕ)
    -- The epoch of R is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The epoch of C is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- A run reaches a state `b` from the genesis state `g`.
    {b : BeaconState preset fork} (toB : Run config checks g ⟨fork, b⟩)
    -- The run `pre` goes from `b` to the split.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The split is in the epoch of `b`.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch b)
    {events eventsF eventsC eventsP : List (BalanceEvent preset)}
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The balance events of `pre`, for steps starting by epoch `highC + 1`, are `eventsP`.
    (replayedP : pre.balanceEvents highC = .ok eventsP) :
    -- Three times the rounding bands of `V`, over the shared run and C's run, come first.
    3 * (∑ v ∈ V, Internal.bandR (eventsF ++ eventsC) v.toNat) +
        -- The bands of the classes and newly slashed keys, over the shared and R's runs, are added.
        (∑ v ∈ stayingKeys pulled counted V, Internal.bandR (eventsF ++ events) v.toNat) +
        3 * (∑ v ∈ previousOnlyKeys counted V, Internal.bandR (eventsF ++ events) v.toNat) +
        (∑ v ∈ joinedKeys pulled counted, Internal.bandR (eventsF ++ events) v.toNat) +
        (∑ v ∈ newlySlashed pulled counted split, Internal.bandR (eventsF ++ events) v.toNat) +
        -- A newly slashed key with an early exit and a sync credit on the shared run adds a band.
        (∑ v ∈ newlySlashed pulled counted split,
          if (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true then
            (if 0 < Internal.syncCr eventsF v.toNat then preset.upwardBand else 0) else 0) +
        -- Keys slashed and charged to depart on C's branch also use a band if credited on `pre`.
        (∑ v ∈ chargedNewlySlashed pulled counted split tailC,
          -- A key credited as proposer or whistleblower in `pre` pays it from a slot of the epoch.
          if 0 < Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat +
            -- Any other key holds a seat, by its sync credit, and pays it from that seat's spare.
            Internal.syncCr eventsP v.toNat then
            preset.upwardBand else 0) +
        -- A cut key with a sync debit holds a seat and pays the rounding of an increment's reward.
        3 * (∑ v ∈ Internal.cutKeys config pulled anc fin split,
          if 0 < Internal.syncD eventsF v.toNat + Internal.syncD events v.toNat then
            (preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
              (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) /
                (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0) ≤
      -- The bound is three times a rounding band for each seat and each slot counted below.
      3 * ((preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1) *
        -- The seats are the sync committee size times a count of committee periods.
        (preset.SYNC_COMMITTEE_SIZE.toNat *
          (((getCurrentEpoch pulled).toNat + 1) /
              max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
            (getCurrentEpoch fin).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 +
          ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) +
          -- The slots of one epoch are added, since `pre` runs inside the split's epoch.
          preset.SLOTS_PER_EPOCH.toNat)) := by
  classical
  obtain ⟨d45, d46, d56, d4v, d5v, d6v⟩ := Internal.classes_disjoint h
  obtain ⟨dSC, dSV⟩ := newlySlashed_disjoint h
  have cutApart := Internal.cut_disjoint h
  have dKV : Disjoint (Internal.cutKeys config pulled anc fin split) V :=
    Finset.disjoint_of_subset_right (fun v hv => by simp [Finset.mem_union, hv]) cutApart
  have dKK : Disjoint (Internal.cutKeys config pulled anc fin split)
      (stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled counted) :=
    Finset.disjoint_of_subset_right (fun v hv => by
      simp only [Finset.mem_union] at hv ⊢
      tauto) cutApart
  have dKS : Disjoint (Internal.cutKeys config pulled anc fin split) (newlySlashed pulled counted
    split) :=
    Finset.disjoint_of_subset_right (fun v hv => by simp [Finset.mem_union, hv]) cutApart
  obtain ⟨B, cardB, creditB⟩ := pre_credit_seat h.genesis h.parameters.lookahead h.altair
    (h.beforePq) (Internal.Setting.delay h) (by have := h.twoSlots; omega)
    toB pre sameEpoch highC
  have altairF : .altair ≤ fork ∧ fork < .pq := ⟨h.altair, h.beforePq⟩
  have whistleblower := h.facts.whistleblower fork
  -- the charged newly slashed keys that were credited on `pre`
  set fP := (chargedNewlySlashed pulled counted split tailC).filter fun v =>
    0 < Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat + Internal.syncCr
      eventsP v.toNat with hfP
  have sumP : (∑ v ∈ chargedNewlySlashed pulled counted split tailC,
      if 0 < Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat + Internal.syncCr
        eventsP v.toNat then
        preset.upwardBand else 0) = preset.upwardBand * fP.card := by
    rw [hfP, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases credit : 0 < Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat +
      Internal.syncCr eventsP v.toNat <;> simp [credit]
  set fB := fP.filter fun v => v.toNat ∈ B with hfB
  set fQ := fP.filter fun v => v.toNat ∉ B with hfQ
  have splitP : fB.card + fQ.card = fP.card :=
    Finset.card_filter_add_card_filter_not (s := fP) (fun v : ValidatorIndex => v.toNat ∈ B)
  have cardFB : fB.card ≤ B.card :=
    Finset.card_le_card_of_injOn (fun v : ValidatorIndex => v.toNat)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)
  -- a charged key credited on `pre`, and not a proposer there, holds a seat of the split
  have seatQ : ∀ v ∈ fQ, ∃ w, split.validators.data[v.toNat]? = some w ∧
      w.pubkey ∈ (split.currentSyncCommittee altairF).value.pubkeys.toList := by
    intro v hv
    obtain ⟨hvP, notB⟩ := Finset.mem_filter.mp hv
    obtain ⟨-, credit⟩ := Finset.mem_filter.mp hvP
    have gross := credit_gross pre highC replayedP v.toNat credit
    rcases creditB v.toNat gross with inB | seat
    · exact absurd inB notB
    · exact seat
  have subQ : fQ ⊆ newlySlashed pulled counted split := fun v hv =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1
  -- the cut keys with a sync debit
  set fK := (Internal.cutKeys config pulled anc fin split).filter fun v =>
    0 < Internal.syncD eventsF v.toNat + Internal.syncD events v.toNat with hfK
  have sumK : (∑ v ∈ Internal.cutKeys config pulled anc fin split,
      if 0 < Internal.syncD eventsF v.toNat + Internal.syncD events v.toNat then
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0) =
      ((preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) * fK.card := by
    rw [hfK, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases debit : 0 < Internal.syncD eventsF v.toNat + Internal.syncD events v.toNat <;> simp
      [debit]
  -- the rounding of an increment's reward at the whistleblower quotient is a third of a band
  have ceil : 3 * ((preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1 := by
    have rounding := h.facts.rounding
    have vector := h.facts.vector
    have := whistle_round_le preset.EFFECTIVE_BALANCE_INCREMENT.toNat _ whistleblower (by omega)
    omega
  -- the upward band of a shared credit is paid by each exited newly slashed key with such a credit
  set fE := (newlySlashed pulled counted split).filter fun v =>
    (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true ∧
      0 < Internal.syncCr eventsF v.toNat with hfE
  have sumE : (∑ v ∈ newlySlashed pulled counted split,
      if (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true then
        (if 0 < Internal.syncCr eventsF v.toNat then preset.upwardBand else 0) else 0) =
      preset.upwardBand * fE.card := by
    rw [hfE, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases exit : (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true <;>
      by_cases credit : 0 < Internal.syncCr eventsF v.toNat <;> simp [exit, credit]
  rw [sum_bandR, sum_bandR, sum_bandR, sum_bandR, sum_bandR, sumE, sumP, sumK]
  have upward := h.facts.upward
  have rounding := h.facts.rounding
  have vector := h.facts.vector
  have bandUp : preset.upwardBand ≤
      2 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1) := by omega
  generalize preset.upwardBand = UP at bandUp ⊢
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1 = β at bandUp ceil ⊢
  generalize ((preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) = cc at ceil ⊢
  generalize preset.SLOTS_PER_EPOCH.toNat = SPE at cardB ⊢
  generalize hSeats : preset.SYNC_COMMITTEE_SIZE.toNat *
    (((getCurrentEpoch pulled).toNat + 1) / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
      (getCurrentEpoch fin).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 +
    ((getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat) /
      max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) = seats
  set fV := V.filter fun v => 0 < ((eventsF ++ eventsC).map (Internal.syncDebit v.toNat)).sum with
    hfV
  set f4 := (stayingKeys pulled counted V).filter fun v =>
    0 < ((eventsF ++ events).map (Internal.syncDebit v.toNat)).sum with hf4
  set f5 := (previousOnlyKeys counted V).filter fun v =>
    0 < ((eventsF ++ events).map (Internal.syncDebit v.toNat)).sum with hf5
  set f6 := (joinedKeys pulled counted).filter fun v =>
    0 < ((eventsF ++ events).map (Internal.syncDebit v.toNat)).sum with hf6
  set fS := (newlySlashed pulled counted split).filter fun v =>
    0 < ((eventsF ++ events).map (Internal.syncDebit v.toNat)).sum with hfS
  set U := fS ∪ fE ∪ fQ with hU
  have subU : U ⊆ newlySlashed pulled counted split :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) subQ
  -- the charged newly slashed keys are not exited by the finalized state
  have dEQ : Disjoint fE fQ := Finset.disjoint_left.mpr fun v hE hQ =>
    chargedNewlySlashed_not_exited h tailC
      (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 (Finset.mem_filter.mp hE).2.1
  have dKf : Disjoint fV fK := dKV.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have dK456 : Disjoint (f4 ∪ f5 ∪ f6) fK := dKK.symm.mono
    (Finset.union_subset_union (Finset.union_subset_union (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have dKU : Disjoint U fK := dKS.symm.mono subU (Finset.filter_subset _ _)
  have dSK : Disjoint (f4 ∪ f5 ∪ f6) U := dSC.mono
    (Finset.union_subset_union (Finset.union_subset_union (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _)) subU
  have dSf : Disjoint fV U := dSV.mono (Finset.filter_subset _ _) subU
  have d45' : Disjoint f4 f5 := d45.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have d46' : Disjoint f4 f6 := d46.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have d56' : Disjoint f5 f6 := d56.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have d4f : Disjoint fV f4 := d4v.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have d5f : Disjoint fV f5 := d5v.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have d6f : Disjoint fV f6 := d6v.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have inj : Function.Injective fun v : ValidatorIndex => v.toNat := fun a b same =>
    UInt64.toNat_inj.mp same
  -- A key debited on the shared segment is debited on C's run, and any other on R's tail.
  -- A key that exited by the finalized epoch and has a shared credit holds a seat of C's run.
  obtain ⟨everyone, hEveryone⟩ : ∃ everyone, everyone = fV ∪ (f4 ∪ f5 ∪ f6 ∪ U ∪ fK) :=
    ⟨_, rfl⟩
  have replayedFC : fromFin.balanceEvents highC = .ok eventsF := by
    have calledNat := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
    have laterNat := UInt64.le_iff_toNat_le.mp h.later
    rw [← DirectSafety.Apriori.Internal.balanceEvents_eq_of_endpoint_le fromFin (high := high)
      (localHigh := highC) (by simp only; omega) (by simp only; omega)]
    exact replayedF
  have union := Internal.seat_union_card h fromFin tail tailC high highC replayed replayedFC
    replayedC
    ((everyone.filter fun v =>
      0 < ((eventsF ++ eventsC).map (Internal.syncDebit v.toNat)).sum ∨
        ((pinTerms config pulled anc fin).exitBeforeFin v.toNat = true ∧
          0 < Internal.syncCr eventsF v.toNat) ∨ v ∈ fQ).image fun v => v.toNat)
    ((everyone.filter fun v => 0 < (events.map (Internal.syncDebit v.toNat)).sum).image
      fun v => v.toNat)
    (fun i hi => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      rcases (Finset.mem_filter.mp hv).2 with debit | ⟨exit, credit⟩ | seat
      · exact .inl debit
      · obtain ⟨w, found, exited⟩ := exited_of_exitBeforeFin exit
        exact .inr
            (.inl ⟨Internal.syncCr_gross_shared fromFin tailC highC replayedFC v.toNat
          credit,
          fun u run p uEarly proposer => Internal.exited_not_proposer h found exited u run p
              uEarly proposer⟩)
      · exact .inr (.inr (seatQ v seat)))
    (fun i hi => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hv).2)
  rw [hSeats] at union
  have cover : (everyone.image fun v => v.toNat) ⊆
      ((everyone.filter fun v =>
        0 < ((eventsF ++ eventsC).map (Internal.syncDebit v.toNat)).sum ∨
          ((pinTerms config pulled anc fin).exitBeforeFin v.toNat = true ∧
            0 < Internal.syncCr eventsF v.toNat) ∨ v ∈ fQ).image fun v => v.toNat) ∪
      ((everyone.filter fun v => 0 < (events.map (Internal.syncDebit v.toNat)).sum).image
        fun v => v.toNat) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    -- a key debited over both runs is debited on one of them
    have debited : 0 < ((eventsF ++ events).map (Internal.syncDebit v.toNat)).sum →
        0 < ((eventsF ++ eventsC).map (Internal.syncDebit v.toNat)).sum ∨
          0 < (events.map (Internal.syncDebit v.toNat)).sum := fun pos => by
      simp only [List.map_append, List.sum_append] at pos ⊢
      omega
    have inEv : v ∈ everyone := hv
    have viaF : 0 < ((eventsF ++ events).map (Internal.syncDebit v.toNat)).sum →
        v ∈ everyone.filter (fun v =>
          0 < ((eventsF ++ eventsC).map (Internal.syncDebit v.toNat)).sum ∨
          ((pinTerms config pulled anc fin).exitBeforeFin v.toNat = true ∧
            0 < Internal.syncCr eventsF v.toNat) ∨ v ∈ fQ) ∨
        v ∈ everyone.filter fun v => 0 < (events.map (Internal.syncDebit v.toNat)).sum := fun pos =>
      (debited pos).elim
        (fun d => .inl (Finset.mem_filter.mpr ⟨inEv, .inl d⟩))
        (fun d => .inr (Finset.mem_filter.mpr ⟨inEv, d⟩))
    have viaK : 0 < Internal.syncD eventsF v.toNat + Internal.syncD events v.toNat →
        v ∈ everyone.filter (fun v =>
          0 < ((eventsF ++ eventsC).map (Internal.syncDebit v.toNat)).sum ∨
          ((pinTerms config pulled anc fin).exitBeforeFin v.toNat = true ∧
            0 < Internal.syncCr eventsF v.toNat) ∨ v ∈ fQ) ∨
        v ∈ everyone.filter fun v => 0 < (events.map (Internal.syncDebit v.toNat)).sum := fun pos =>
      viaF (by simp only [Internal.syncD, List.map_append, List.sum_append] at pos ⊢; omega)
    have inV : v ∈ everyone.filter (fun v =>
        0 < ((eventsF ++ eventsC).map (Internal.syncDebit v.toNat)).sum ∨
        ((pinTerms config pulled anc fin).exitBeforeFin v.toNat = true ∧
          0 < Internal.syncCr eventsF v.toNat) ∨ v ∈ fQ) ∨
        v ∈ everyone.filter fun v => 0 < (events.map (Internal.syncDebit v.toNat)).sum := by
      have split : v ∈ fV ∪ (f4 ∪ f5 ∪ f6 ∪ U ∪ fK) := hEveryone ▸ hv
      rcases Finset.mem_union.mp split with member | member
      · exact .inl (Finset.mem_filter.mpr ⟨inEv, .inl (Finset.mem_filter.mp member).2⟩)
      · rcases Finset.mem_union.mp member with member | member
        · rcases Finset.mem_union.mp member with member | member
          · rcases Finset.mem_union.mp member with member | member
            · rcases Finset.mem_union.mp member with member | member
              · exact viaF (Finset.mem_filter.mp member).2
              · exact viaF (Finset.mem_filter.mp member).2
            · exact viaF (Finset.mem_filter.mp member).2
          · rcases Finset.mem_union.mp member with member | member
            · rcases Finset.mem_union.mp member with member | member
              · exact viaF (Finset.mem_filter.mp member).2
              · exact .inl (Finset.mem_filter.mpr
                  ⟨inEv, .inr (.inl (Finset.mem_filter.mp member).2)⟩)
            · exact .inl (Finset.mem_filter.mpr ⟨inEv, .inr (.inr member)⟩)
        · exact viaK (Finset.mem_filter.mp member).2
    rcases inV with c | r
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, c, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, r, rfl⟩)
  have union' := (Finset.card_le_card cover).trans union
  have dEQU : Disjoint (f4 ∪ f5 ∪ f6 ∪ U) fK := Finset.disjoint_union_left.mpr ⟨dK456, dKU⟩
  have disjoint : Disjoint fV (f4 ∪ f5 ∪ f6 ∪ U ∪ fK) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨⟨⟨d4f, d5f⟩, d6f⟩, dSf⟩, dKf⟩
  rw [hEveryone, Finset.card_image_of_injective _ inj, Finset.card_union_of_disjoint disjoint,
    Finset.card_union_of_disjoint dEQU, Finset.card_union_of_disjoint dSK,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d46', d56'⟩),
    Finset.card_union_of_disjoint d45'] at union'
  have subS : fS.card ≤ U.card :=
    Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
  have subEQ : fE.card + fQ.card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint dEQ]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
  have linear : 3 * fV.card + f4.card + 3 * f5.card + f6.card + 3 * U.card + fK.card ≤
      3 * seats := by
    omega
  have key := bands_arith UP β cc SPE seats fV.card f4.card f5.card f6.card fS.card fE.card
    fQ.card fB.card U.card fK.card bandUp ceil linear subS subEQ (cardFB.trans cardB)
  rw [← splitP]
  linarith

/-- The flag reward of one increment is at most the reward of one increment. -/
private theorem flagRate_le (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).flagRate ≤
      (pinTerms config state ancestor finalizedState).perIncrement := by
  show _ * _ / _ ≤ _
  have weights : (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum ≤ WEIGHT_DENOMINATOR.toNat := by
    decide
  exact (Nat.div_le_div_right (Nat.mul_le_mul_left _ weights)).trans
    (Nat.mul_div_cancel _ (by decide : 0 < WEIGHT_DENOMINATOR.toNat)).le

/-- The rewards of the keys of a set that a test marks fit a quotient.

The quotient is of the sum over the positions that meet a stronger test.

Each reward is a quotient of the key's value.

A sum of quotients is at most the quotient of the sum. -/
private theorem floor_aux {A : Finset ValidatorIndex} {S : Finset ℕ} {P : ℕ → Prop}
    [DecidablePred P] {c q : ℕ} (f : ℕ → ℕ) (rb : ℕ → Bool)
    (inside : ∀ v ∈ A, rb v.toNat = true → v.toNat ∈ S ∧ P v.toNat) :
    ∑ v ∈ A.filter (fun v => rb v.toNat = true), f v.toNat / q ≤
      (∑ i ∈ S.filter P, f i + c) / q :=
  le_trans (DirectSafety.Apriori.Internal.sum_div_le (A.filter fun v => rb v.toNat = true)
    (fun v : ValidatorIndex => f v.toNat) q)
    (Nat.div_le_div_right (Nat.le_trans (voters_sum_le f fun v hv =>
      Finset.mem_filter.mpr (inside v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2))
      (Nat.le_add_right _ _)))

/-- R's branch budget covers whistleblower rewards, slashings, proposer rewards and rounding. -/
theorem branchR_split (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    -- Some amounts `Wh` and `W` split R's branch budget as below.
    ∃ Wh W : ℕ, (pinTerms config state ancestor finalizedState).branchR =
      -- The budget is three times `Wh`, `W` and the slashed, proposer and rounding charges.
      3 * (Wh + W + preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (pinTerms config state ancestor finalizedState).slashedR +
        (pinTerms config state ancestor finalizedState).depth *
          (pinTerms config state ancestor finalizedState).proposerCredit +
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1) *
          ((pinTerms config state ancestor finalizedState).depth * preset.SLOTS_PER_EPOCH.toNat +
            (pinTerms config state ancestor finalizedState).depth *
              (pinTerms config state ancestor finalizedState).depositRecipients +
            preset.SYNC_COMMITTEE_SIZE.toNat *
              (((getCurrentEpoch state).toNat + 1) /
                  max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
                (getCurrentEpoch finalizedState).toNat /
                  max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 +
                (pinTerms config state ancestor finalizedState).depth /
                  max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat))) ∧
      -- The remainder `W` holds the flag gain of two windows for each slashed charge.
      (pinTerms config state ancestor finalizedState).slashedR *
          (2 * (pinTerms config state ancestor finalizedState).depthFin *
            (pinTerms config state ancestor finalizedState).flagRate) +
        -- It also holds the leak of one increment for each slashed charge.
        (pinTerms config state ancestor finalizedState).slashedR *
          (pinTerms config state ancestor finalizedState).slashLeak +
        -- It also holds the unit gain for each slashed charge.
        (pinTerms config state ancestor finalizedState).unitGain *
          (pinTerms config state ancestor finalizedState).slashedR ≤ W ∧
      -- `Wh` pays the whistleblower reward of any set of keys `A`.
      ∀ A : Finset ValidatorIndex,
        -- The keys are those that R's call reads as slashed on its branch.
        ∑ v ∈ A.filter (fun v => (pinTerms config state ancestor finalizedState).slashedRB v.toNat
          -- Each reward is the larger of two amounts, one at the key's effective balance and rise.
          = true), max (balanceAt state v.toNat +
            (pinTerms config state ancestor finalizedState).rise v.toNat)
              -- The other amount is at its finalized effective balance.
              (balanceAt finalizedState v.toNat) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤ Wh := by
  -- The slashed charge is an increment and the leak of the dropped balance; the leak joins `W`.
  have charge : ∀ d p a b Q f : ℕ, f ≤ p → a ≤ b →
      2 * d * f + d * (2 * p + a / Q + 1) ≤ d * (2 * (2 * p) + b / Q + 1) :=
    fun d p a b Q f le ab => by
      have floor := Nat.div_le_div_right (c := Q) ab
      calc 2 * d * f + d * (2 * p + a / Q + 1) = d * (2 * f + (2 * p + a / Q + 1)) := by ring
        _ ≤ d * (2 * (2 * p) + b / Q + 1) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨W, D, U, split, gain, unit, floorW⟩ : ∃ W D U : ℕ,
      (pinTerms config state ancestor finalizedState).branchR =
      3 * (W + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + D) *
          (pinTerms config state ancestor finalizedState).slashedR +
        U * (pinTerms config state ancestor finalizedState).slashedR +
        (pinTerms config state ancestor finalizedState).depth *
          (pinTerms config state ancestor finalizedState).proposerCredit +
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1) *
          ((pinTerms config state ancestor finalizedState).depth * preset.SLOTS_PER_EPOCH.toNat +
            (pinTerms config state ancestor finalizedState).depth *
              (pinTerms config state ancestor finalizedState).depositRecipients +
            preset.SYNC_COMMITTEE_SIZE.toNat *
              (((getCurrentEpoch state).toNat + 1) /
                  max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
                (getCurrentEpoch finalizedState).toNat /
                  max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 +
                (pinTerms config state ancestor finalizedState).depth /
                  max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat))) ∧
      2 * (pinTerms config state ancestor finalizedState).depthFin *
          (pinTerms config state ancestor finalizedState).flagRate +
        (pinTerms config state ancestor finalizedState).slashLeak ≤ D ∧
      U = (pinTerms config state ancestor finalizedState).unitGain ∧
      ∀ A : Finset ValidatorIndex,
        ∑ v ∈ A.filter (fun v => (pinTerms config state ancestor finalizedState).slashedRB v.toNat
          = true), max (balanceAt state v.toNat +
            (pinTerms config state ancestor finalizedState).rise v.toNat)
              (balanceAt finalizedState v.toNat) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤ W := by
    refine ⟨_, _, _, rfl, ?_, rfl, fun A => ?_⟩
    · exact charge _ _ _ _ _ _ (flagRate_le _ _ _ _)
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    · -- The reward of a key is read at its position among the keys slashed on this branch.
      refine floor_aux (A := A) (fun i => max (balanceAt state i +
        (pinTerms config state ancestor finalizedState).rise i) (balanceAt finalizedState i))
        (fun i => (pinTerms config state ancestor finalizedState).slashedRB i) fun v _ flag => ?_
      refine ⟨Finset.mem_range.mpr (slashedRB_lt config state ancestor finalizedState flag), ?_⟩
      rw [Internal.slashedRB_eq] at flag
      exact of_decide_eq_true flag
  subst unit
  refine ⟨W, D * (pinTerms config state ancestor finalizedState).slashedR +
    (pinTerms config state ancestor finalizedState).unitGain *
      (pinTerms config state ancestor finalizedState).slashedR, by rw [split]; ring, ?_, floorW⟩
  have step : (pinTerms config state ancestor finalizedState).slashedR *
      (2 * (pinTerms config state ancestor finalizedState).depthFin *
          (pinTerms config state ancestor finalizedState).flagRate +
        (pinTerms config state ancestor finalizedState).slashLeak) ≤
      D * (pinTerms config state ancestor finalizedState).slashedR :=
    (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right _ gain)
  rw [Nat.mul_add] at step
  omega

/-- The sync part of the proposer credit is at most the proposer credit. -/
theorem syncProposer_le_credit (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).syncProposer ≤
      (pinTerms config state ancestor finalizedState).proposerCredit :=
  Nat.le_add_left _ _

/-- Keys of R's registry newly slashed on C's branch whose rise funds whistleblower rewards.

They are active at C and do not qualify for R's slashing or slashable-exit charges. -/
def activeNewlySlashed (config : Config) (pulled anc fin counted split : BeaconState preset fork) :
    Finset ValidatorIndex :=
  (newlySlashed pulled counted split).filter fun v =>
    (¬ (pinTerms config pulled anc fin).slashedRB v.toNat = true ∧
      ¬ PinTerms.exitedSlashable anc pulled v.toNat = true) ∧
    isActiveAt counted (getCurrentEpoch counted) v.toNat = true

/-- The largest cap of a fork is at most that of a later fork. -/
theorem drawCap_le_of_le {f1 f2 : Fork} (later : f1 ≤ f2) (caps : CapOrder preset) :
    drawCap preset f1 ≤ drawCap preset f2 := by
  unfold drawCap
  by_cases e1 : .pectra ≤ f1
  · simp only [e1, ↓reduceIte, show .pectra ≤ f2 from Nat.le_trans e1 later, le_refl]
  by_cases e2 : .pectra ≤ f2
  · simp only [e1, e2, ↓reduceIte]
    exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans caps.activation caps.compounding)
  · simp [e1, e2]

/-- On a state reached from genesis, an effective balance is at most the largest cap of its fork. -/
theorem effectiveAt_le_drawCap {g0 x : ForkedBeaconState preset} (shared : Run config checks g0 x)
    (genesis : Genesis (config := config) (checks := checks) g0) (caps : CapOrder preset)
    (i : ℕ) :
    effectiveAt x i ≤ drawCap preset x.fork := by
  unfold drawCap
  split_ifs with electra
  · exact effectiveAt_le_capMax shared genesis caps i
  · exact effectiveAt_le_cap_pre shared genesis caps electra i

/-- The share of the cap budget for joined keys outside R's registry.

At a high gain rate each takes the largest cap of the fork. -/
def capUse (config : Config) (pulled anc fin counted : BeaconState preset fork) : ℕ :=
  if (pinTerms config pulled anc fin).gainHigh = true then
    ((joinedKeys pulled counted).filter fun v => pulled.validators.data.size ≤ v.toNat).card *
      drawCap preset fork
  else 0

end Internal

end Terms
end PinDrift
end EthLib.Consensus.Models.Network
