module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
public import EthLib.Consensus.Proofs.AccountablePq.PqEntrySlashed
-- The proofs use private lemmas: the slashing non-debit, the floor walk and the window budgets.
import all EthLib.Consensus.Proofs.DirectSafety.IntervalBounds
import all EthLib.Consensus.Proofs.DirectSafety.LeakFloor
import all EthLib.Consensus.Proofs.DirectSafety.LossBudgetFork
import all EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
-- The base bound uses the private credit split of the whistleblower bound.
import all EthLib.Consensus.Proofs.DirectSafety.Apriori.Whistleblower
-- They also use the private hysteresis at the PQ entry state, counts and upgrade facts.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryCount
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
-- The excess bound uses the private reserve cut at the end of a supported branch.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryCredits
-- They also use the cap of a key slashed at `x` along a run.
import EthLib.Consensus.Proofs.StakeMovement

/-!
# The growth from the split state of the slack, the excess and the base

Each number here is read at the PQ entry state, and bounded by its value at the split state `x`.

The bound adds only what the window from `x` can change.

The slack of a key grows only when its balance falls, so the loss budget bounds its growth.

The excess of a key grows only when its balance rises, so the gain budget bounds its growth.

A key that activates in the window adds at most one band to each.

The slashable base grows with the gains of the window and with its deposits.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The slack of one key -/

/-- From Electra and before PQ, the upgrades of a slot keep every balance. -/
private theorem upgrades_keep_balances {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (electra : .pectra ≤ s.fork) (i : Nat) :
    s.fork ≤ t.fork ∧ (t.fork < .pq → actualBalanceAt t i = actualBalanceAt s i) := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨later, kept⟩ := ih next rest (Nat.le_trans electra (Nat.le_of_lt next.property))
    refine ⟨Nat.le_trans (Nat.le_of_lt next.property) later, fun early => ?_⟩
    rw [kept early]
    have nextEarly : next.val.fork < .pq := Nat.lt_of_le_of_lt later early
    obtain ⟨source, before⟩ := s
    cases source <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at nextOk
    -- No state before Electra starts these upgrades.
    any_goals (exfalso; revert electra; dsimp only; decide)
    -- Fulu and Gloas carry the balances.
    · obtain ⟨_, upgraded, rfl⟩ := nextOk
      simp only [actualBalanceAt, (upgradeToFulu_spec upgraded).2.1]
    · obtain ⟨_, upgraded, rfl⟩ := nextOk
      simp only [actualBalanceAt, (upgradeToGloas_spec upgraded).2.1]
    -- Heze carries every field it keeps.
    · obtain ⟨_, upgraded, rfl⟩ := nextOk
      obtain rfl := upgradeToHeze_ok_iff.mp upgraded
      rfl
    -- The upgrade to PQ ends at PQ.
    · obtain ⟨_, _, rfl⟩ := nextOk
      exact absurd nextEarly (Nat.lt_irrefl _)
  | case2 s notDue =>
    cases ok
    exact ⟨Nat.le_refl _, fun _ => rfl⟩

/-- From Electra and before PQ, an effective balance at the end of a run has a funded origin.

Either it is at most the effective balance at the start, or the run splits at a witness.

The end value is at most the effective balance of the witness, which is at most its balance. -/
private theorem effective_origin_electra {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (early : y.fork < .pq)
    (i : Nat) (inside : i < x.state.validators.data.size) :
    effectiveAt y i ≤ effectiveAt x i ∨
      ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m) (post : Run config checks m y),
        pre.append post = tail ∧ effectiveAt y i ≤ effectiveAt m i ∧
          effectiveAt m i ≤ actualBalanceAt m i := by
  induction tail with
  | nil => exact .inl (Nat.le_refl _)
  | @snoc m n pre step ih =>
    have room := Nat.lt_of_lt_of_le inside pre.validators_size_le
    -- One step keeps or lowers the effective balance, or leaves it funded by the balance.
    have one : effectiveAt n i ≤ effectiveAt m i ∨ effectiveAt n i ≤ actualBalanceAt n i := by
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact .inl (Nat.le_of_eq (effectiveKept_processBlock blockRun.processedOk i room))
      | slot ok =>
        obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
        have update := balanceDrift_slot_upper advanced i room
        have lowered := balanceDrift_upgrades_upper upgraded i
        have electraM : .pectra ≤ m.fork :=
          Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
        have kept := (upgrades_keep_balances upgraded electraM i).2 early
        change effectiveAt ⟨m.fork, next⟩ i ≤
          max (effectiveAt m i) (actualBalanceAt ⟨m.fork, next⟩ i) at update
        rcases Nat.le_total (effectiveAt m i) (actualBalanceAt ⟨m.fork, next⟩ i) with le | le
        · rw [Nat.max_eq_right le] at update
          exact .inr (by omega)
        · rw [Nat.max_eq_left le] at update
          exact .inl (by omega)
    rcases one with lower | funded
    · rcases ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early) with kept | ⟨k, head, rest, split,
        eq, below⟩
      · exact .inl (lower.trans kept)
      · exact .inr ⟨k, head, rest.snoc step, by simp only [Run.append, split], lower.trans eq,
          below⟩
    · exact .inr ⟨n, pre.snoc step, .nil, rfl, Nat.le_refl _, funded⟩

open EthLib.Consensus.DirectSafety.Internal in
/-- Over linked events, a floor below the start balance and a margin stays below the end.

A slashing must not lower the balance, and every other event keeps the floor less its debits. -/
private theorem floor_le_of_linked {i low : Nat} :
    ∀ (events : List (BalanceEvent preset)) (b c K : Nat), Linked i b c events →
      low ≤ b + K →
      (∀ e ∈ events, e.source = .slashings →
        actualBalanceAt e.before i ≤ actualBalanceAt e.after i) →
      (∀ e ∈ events, e.source ≠ .slashings →
        min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
          Apriori.Internal.floorPenaltyDebit i e +
            Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e) →
      low ≤ c + K + (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum
  | [], b, c, K, linked, start, _, _ => by
    change c = b at linked
    subst linked
    simpa using start
  | e :: rest, b, c, K, linked, start, slashes, floors => by
    obtain ⟨first, linkedRest⟩ := linked
    have slashesRest := fun d member => slashes d (List.mem_cons_of_mem e member)
    have floorsRest := fun d member => floors d (List.mem_cons_of_mem e member)
    simp only [List.map_cons, List.sum_cons]
    by_cases slash : e.source = .slashings
    · -- A slashing does not lower the balance, so the margin carries over.
      have up := slashes e List.mem_cons_self slash
      have later := floor_le_of_linked rest _ c K linkedRest (by omega) slashesRest floorsRest
      omega
    · -- Another event keeps the floor, less its debits.
      have kept := floors e List.mem_cons_self slash
      have later := floor_le_of_linked rest _ c
        (K + (Apriori.Internal.floorPenaltyDebit i e +
          Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e)) linkedRest
        (by
          rcases Nat.le_total low (actualBalanceAt e.before i) with le | le
          · rw [Nat.min_eq_left le] at kept
            omega
          · rw [Nat.min_eq_right le] at kept
            omega)
        slashesRest floorsRest
      omega


/-- A key active at two epochs of a run is active at an epoch in between. -/
private theorem active_of_between {u v w : Validator} {first middle last : Epoch}
    (one : ValidatorLifecycle u v) (two : ValidatorLifecycle v w)
    (start : isActiveValidator u first = true) (finish : isActiveValidator w last = true)
    (early : first.toNat ≤ middle.toNat) (late : middle.toNat ≤ last.toNat) :
    isActiveValidator v middle = true := by
  have activation := one.activationEpoch (Consensus.Internal.assigned_of_active start)
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  have bound := v.exitEpoch.toNat_lt
  have bound' := w.exitEpoch.toNat_lt
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt] at start finish ⊢
  rw [activation]
  by_cases unset : v.exitEpoch = FAR_FUTURE_EPOCH
  · rw [unset, far]
    rw [unset, far] at bound
    omega
  · rw [← two.exitEpoch unset]
    omega

open EthLib.Consensus.DirectSafety.Internal in
/-- From Electra, a floor within the cap of a key stays below its balance, less its debits.

The key is active at the start of the run, and active and unslashed at its end before PQ.

The margin is how far the floor is above the balance at the start. -/
private theorem floor_le_balance_of_run {g m y : ForkedBeaconState preset}
    (shared : Run config checks g m) (genesis : Genesis config checks g) (caps : CapOrder preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {high : Nat}
    (tail : Run config checks m y) (electra : .pectra ≤ m.fork) (early : y.fork < .pq)
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    {i : Nat} {v w : Validator} (found : m.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch m.state) = true)
    (located : y.state.validators.data[i]? = some w)
    (activeY : isActiveValidator w (getCurrentEpoch y.state) = true)
    (unslashed : w.slashed = false)
    (low : Nat) (lowCap : low ≤ (withdrawalMaxEffectiveBalance preset m.fork v).toNat) :
    low ≤ actualBalanceAt y i + (low - actualBalanceAt m i) +
      (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
      (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum := by
  obtain ⟨linked, -, gone, floors, -⟩ := run_walk shared genesis caps twoSlots delay high i v
    found active low lowCap tail small (.inl electra) (Apriori.Internal.PqGuard.of_lt_pq early)
    endEpoch replayed
  have recentY : Recent i y := ⟨w, located, .inl activeY⟩
  -- The position fits 64 bits, so it reads back as the index of the key.
  have indexable := (run_justified_separated (shared.append tail) genesis).1.registryIndexable
  have numeric := toNat_toUInt64_of_indexable indexable (Array.getElem?_eq_some_iff.mp located).1
  have foundM : m.state.validators.data[i.toUInt64.toNat]? = some v := by
    rw [numeric]
    exact found
  have locatedY : y.state.validators.data[i.toUInt64.toNat]? = some w := by
    rw [numeric]
    exact located
  refine floor_le_of_linked events _ _ _ linked (by omega) (fun e member source => ?_)
    fun e member source => floors e member source
      (Classical.byContradiction fun out => gone e member out recentY)
  -- A key unslashed at the end loses nothing at a slashing.
  have up := intervalLoss_event_nondebit shared tail genesis (.of_lt_pq early) high endEpoch events
    replayed i.toUInt64 v w foundM locatedY unslashed e member source
  rwa [numeric] at up

/-- From Electra, the slack of a key grows at most by its debits over a run before PQ.

The key is active at the start, and active and unslashed at the end. -/
private theorem slack_le_of_run {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g) (caps : CapOrder preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {high : Nat}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (early : y.fork < .pq)
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    {i : Nat} {v w : Validator} (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (located : y.state.validators.data[i]? = some w)
    (activeY : isActiveValidator w (getCurrentEpoch y.state) = true)
    (unslashed : w.slashed = false) :
    effectiveAt y i - actualBalanceAt y i ≤ (effectiveAt x i - actualBalanceAt x i) +
      (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
      (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum := by
  rcases effective_origin_electra tail electra early i (Array.getElem?_eq_some_iff.mp found).1 with
    kept | ⟨m, pre, post, rfl, eq, below⟩
  · -- The effective balance at the end is at most that at `x`, so within the cap at `x`.
    have cap := Apriori.Internal.effectiveAt_le_withdrawalMax shared genesis caps found
    have walked := floor_le_balance_of_run shared genesis caps twoSlots delay tail electra early
      small endEpoch replayed found active located activeY unslashed (effectiveAt y i)
      (kept.trans cap)
    omega
  · -- The run splits at a witness whose balance funds the effective balance at the end.
    obtain ⟨first, firstOk⟩ := pre.balanceEvents_ok_any_fork high
    obtain ⟨second, secondOk⟩ := post.balanceEvents_ok_any_fork high
    rw [Apriori.Internal.balanceEvents_append pre post high firstOk secondOk] at replayed
    obtain rfl := Except.ok.inj replayed
    have middleEarly : m.fork < .pq :=
      Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early
    have electraM : .pectra ≤ m.fork := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    -- The key is active at the witness, between its activity at `x` and at the end.
    obtain ⟨u, atM, one⟩ := (pre.registryLifecycle (.of_lt_pq middleEarly)).validators i v found
    obtain ⟨w', atY, two⟩ := (post.registryLifecycle (.of_lt_pq early)).validators i u atM
    obtain rfl : w' = w := Option.some.inj (atY.symm.trans located)
    have activeM := active_of_between one two active activeY
      (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps))
      (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps))
    have cap := Apriori.Internal.effectiveAt_le_withdrawalMax (shared.append pre) genesis caps atM
    have walked := floor_le_balance_of_run (shared.append pre) genesis caps twoSlots delay post
      electraM early small endEpoch secondOk atM activeM located activeY unslashed
      (effectiveAt y i) (eq.trans cap)
    simp only [List.map_append, List.sum_append]
    omega

/-! ## The keys that activate in the window -/

/-- The positions of the validators active at a state. -/
private abbrev activeSet (u : ForkedBeaconState preset) : Finset Nat :=
  ((getActiveValidatorIndices u.state (getCurrentEpoch u.state)).map UInt64.toNat).toFinset

/-- A position holding a validator active at a state is in its active set. -/
private theorem mem_activeSet {u : ForkedBeaconState preset} (indexable : u.state.RegistryIndexable)
    {n : Nat} {v : Validator} (found : u.state.validators.data[n]? = some v)
    (active : isActiveValidator v (getCurrentEpoch u.state) = true) : n ∈ activeSet u := by
  have numeric := toNat_toUInt64_of_indexable indexable (Array.getElem?_eq_some_iff.mp found).1
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨n.toUInt64,
    (mem_getActiveValidatorIndices_of_indexable indexable).mpr
      ⟨v, by rw [numeric]; exact found, active⟩, numeric⟩)

/-- A validator after the upgrade to PQ is the one before it, with the same balance fields.

It was active in each epoch where it is active after it. -/
private theorem migrated_at {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok post) {n : Nat} {w : Validator}
    (located : post.validators.data[n]? = some w) :
    ∃ v, pre.validators.data[n]? = some v ∧ w.slashed = v.slashed ∧
      w.activationEpoch = v.activationEpoch ∧
      ∀ epoch, isActiveValidator w epoch = true → isActiveValidator v epoch = true := by
  have size := upgradeToPq_validators_size upgraded
  have inside' := (Array.getElem?_eq_some_iff.mp located).1
  have inside : n < pre.validators.data.size := by omega
  have holds := migrated_getElem upgraded n inside inside'
  obtain rfl : post.validators.data[n] = w := by
    rw [Array.getElem?_eq_getElem inside'] at located
    exact Option.some.inj located
  have facts := migrated_facts holds
  exact ⟨_, Array.getElem?_eq_getElem inside, facts.2.1, facts.2.2.1, migrated_active holds⟩

/-- From Electra, the keys active at the PQ entry state and not at `x` fit the window.

Each was scheduled to activate at `x`, or the window gave it its activation epoch.

So their number is at most the activations of the window from `x`. -/
private theorem fresh_card_le_of_enterPq {g x s t : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    ((activeSet t).filter (· ∉ activeSet x)).card ≤
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
  classical
  have indexableT := (run_justified_separated ((shared.append tail).snoc (.slot crossing))
    genesis).1.registryIndexable
  have indexableX := (run_justified_separated shared genesis).1.registryIndexable
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  let branch := (tail.withoutPq twoSlots early).snoc (.slot slot)
  have heze : Fork.hegota < .pq := by decide
  have life := branch.registryLifecycle (.of_lt_pq heze)
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps branch.chainSteps)
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := getCurrentEpoch_upgradeToPq upgraded
  have hezeEpoch : getCurrentEpoch (⟨.hegota, pre⟩ : ForkedBeaconState preset).state =
      getCurrentEpoch pre := rfl
  rw [hezeEpoch] at later
  -- The window gives its activation epoch to few keys.
  have assigned := Apriori.Internal.unassigned_assignment_count (config := config.withoutPq)
    (shared.withoutPq twoSlots before) genesis.withoutPq branch caps aligned electra true
    (fun off => absurd off (by decide)) (fun late => absurd late (Nat.not_le_of_lt heze)) positive
  -- The keys scheduled at `x` are the positions of a count.
  let scheduled : Validator → Bool := fun v =>
    decide (getCurrentEpoch x.state < v.activationEpoch) && v.activationEpoch != FAR_FUTURE_EPOCH
  have positions := countP_eq_card_positions scheduled x.state.validators.data.toList
  -- The keys given an activation epoch by the window.
  let fresh := (Finset.range pre.validators.data.size).filter fun i =>
    (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
        FAR_FUTURE_EPOCH ∧
      (pre.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
        FAR_FUTURE_EPOCH ∧
      ((pre.validators.data[i]?).all fun v =>
        decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true
  refine (Finset.card_le_card (t := ((Finset.range x.state.validators.data.toList.length).filter
      fun i => (x.state.validators.data.toList[i]?).any scheduled) ∪ fresh) ?_).trans
    ((Finset.card_union_le _ _).trans ?_)
  · intro n member
    obtain ⟨inT, notX⟩ := Finset.mem_filter.mp member
    obtain ⟨w, atT, activeT⟩ := Internal.active_position _ indexableT inT
    obtain ⟨v, atH, -, activation, activeH⟩ := migrated_at upgraded atT
    replace activeH := activeH _ activeT
    have exitBound := v.exitEpoch.toNat_lt
    change isActiveValidator w (getCurrentEpoch post) = true at activeT
    rw [epoch] at activeT activeH
    have assignedH := Consensus.Internal.assigned_of_active activeH
    have insideH := (Array.getElem?_eq_some_iff.mp atH).1
    cases atX : x.state.validators.data[n]? with
    | none =>
      -- A key that joined in the window had its activation epoch from the window.
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr insideH, ?_⟩)
      simp only [atX, atH, Option.map_none, Option.getD_none, Option.map_some, Option.getD_some,
        Option.all_some]
      refine ⟨trivial, assignedH, ?_⟩
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeH
      simp [UInt64.le_of_lt (UInt64.lt_of_le_of_lt activeH.1 activeH.2)]
    | some u =>
      obtain ⟨v', atH', kept⟩ := life.validators n u atX
      obtain rfl : v' = v := Option.some.inj (atH'.symm.trans atH)
      by_cases far : u.activationEpoch = FAR_FUTURE_EPOCH
      · -- An unassigned key at `x` had its activation epoch from the window.
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr insideH, ?_⟩)
        simp only [atX, atH, Option.map_some, Option.getD_some, Option.all_some]
        refine ⟨far, assignedH, ?_⟩
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeH
        simp [UInt64.le_of_lt (UInt64.lt_of_le_of_lt activeH.1 activeH.2)]
      · -- An assigned key not active at `x` had not activated there, so it was scheduled.
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by simpa using (Array.getElem?_eq_some_iff.mp atX).1), ?_⟩)
        have inactive : isActiveValidator u (getCurrentEpoch x.state) = false := by
          cases flag : isActiveValidator u (getCurrentEpoch x.state)
          · rfl
          · exact absurd (mem_activeSet indexableX atX flag) notX
        have same := kept.activationEpoch far
        have bound := u.exitEpoch.toNat_lt
        have far' : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
        simp only [Array.getElem?_toList, atX, Option.any_some, scheduled, Bool.and_eq_true,
          decide_eq_true_eq, bne_iff_ne, ne_eq]
        refine ⟨?_, far⟩
        simp only [isActiveValidator, Bool.and_eq_true, Bool.and_eq_false_iff,
          decide_eq_true_eq, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
          UInt64.lt_iff_toNat_lt] at inactive activeH ⊢
        rw [same] at activeH
        rcases inactive with early' | exited
        · omega
        · -- An exited key keeps its exit, so it is not active at the Heze state either.
          by_cases unset : u.exitEpoch = FAR_FUTURE_EPOCH
          · rw [unset, far'] at exited
            omega
          · rw [kept.exitEpoch unset] at activeH
            omega
  · -- The scheduled keys are counted at `x`, and the assigned ones fit the funding.
    have counted : ((Finset.range x.state.validators.data.toList.length).filter
        fun i => (x.state.validators.data.toList[i]?).any scheduled).card =
        scheduledActivationCount x := positions.symm
    rw [hezeEpoch] at assigned
    change fresh.card ≤ _ at assigned
    have epochs : (getCurrentEpoch pre).toNat - (getCurrentEpoch x.state).toNat + 1 ≤
        driftHorizon x high + 2 := by
      unfold driftHorizon
      rw [epoch] at window
      omega
    have funding := Nat.div_le_div_right (c := preset.MAX_EFFECTIVE_BALANCE.toNat)
      (Nat.add_le_add_left (Nat.mul_le_mul_left (depositCapFor config true) epochs)
        (unassignedPreStake x + fundingCarry x))
    simp only [windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
    change _ ≤ _ at assigned
    have same : depositCapFor config.withoutPq true = depositCapFor config true := rfl
    rw [same] at assigned
    omega

/-- From Electra, the slack at the PQ entry state is at most the slack at `x` plus its growth.

The growth is the loss budget of the window and one downward band per activation of the window.

The slashed keys add at most their effective stake at the PQ entry state. -/
theorem startSlack_le_growth_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    startSlack t ≤ startSlack x + lossBudgetWith (config := config) true x high +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
          (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 *
        preset.downwardBand +
      slashedLockedStake t := by
  classical
  have count := fresh_card_le_of_enterPq shared tail genesis caps aligned twoSlots positive electra
    crossing early entered window
  obtain ⟨hyst, matched⟩ := hysteresis_of_enterPq (shared.append tail) genesis caps bands
    activation crossing early entered
  have invariantT := (run_justified_separated ((shared.append tail).snoc (.slot crossing))
    genesis).1
  have indexableX := (run_justified_separated shared genesis).1.registryIndexable
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  subst same
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  have heze : Fork.hegota < .pq := by decide
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := getCurrentEpoch_upgradeToPq upgraded
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  let sharedW := shared.withoutPq twoSlots before
  let branch := (tail.withoutPq twoSlots early).snoc (.slot slot)
  obtain ⟨events, replayed⟩ := branch.balanceEvents_ok_any_fork high
  -- The penalties and the partials of the keys active at `x` fit the window.
  have penalties := active_penalties_le sharedW branch supported twoSlots electra replayed
  have partials := active_partials_le sharedW branch supported twoSlots electra replayed
  obtain ⟨genesisW, -, -, -, -, endEpoch, guardW, small, -⟩ := supported
  obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := guardW
  -- The sums read the positions of the active validators.
  let t : ForkedBeaconState preset := ⟨.pq, post⟩
  change ((activeSet t).filter (· ∉ activeSet x)).card ≤ _ at count
  let slackAt (u : ForkedBeaconState preset) (n : Nat) := effectiveAt u n - actualBalanceAt u n
  let charge (n : Nat) := slackAt x n + (events.map (Internal.unslashedPenaltyDebit x n)).sum +
    (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat n))).sum
  let locked (v : Validator) :=
    if v.slashed && decide (getCurrentEpoch t.state < v.withdrawableEpoch) then
      v.effectiveBalance.toNat
    else 0
  have atT : startSlack t = ∑ n ∈ activeSet t, slackAt t n :=
    Internal.active_sum_eq t invariantT.registryIndexable (slackAt t)
  have atX : ∑ n ∈ activeSet x, charge n = startSlack x +
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
        (events.map (Internal.unslashedPenaltyDebit x i.toNat)).sum).sum +
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i.toNat))).sum).sum := by
    have one := Internal.active_sum_eq x indexableX fun n =>
      effectiveAt x n - actualBalanceAt x n
    have two := Internal.active_sum_eq x indexableX fun n =>
      (events.map (Internal.unslashedPenaltyDebit x n)).sum
    have three := Internal.active_sum_eq x indexableX fun n =>
      (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat n))).sum
    unfold startSlack
    rw [one, two, three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have lockedSum : slashedLockedStake t = ∑ n ∈ Finset.range t.state.validators.data.toList.length,
      (t.state.validators.data.toList[n]?.map locked).getD 0 :=
    sum_map_eq_sum_range _ locked
  -- Each active key at `t` is charged by `x`, locked as slashed, or new with one band.
  have point : ∀ n ∈ activeSet t, slackAt t n ≤
      ((if n ∈ activeSet x then charge n else 0) +
        (t.state.validators.data.toList[n]?.map locked).getD 0) +
      (if n ∈ activeSet x then 0 else preset.downwardBand) := by
    intro n member
    obtain ⟨w, atT, activeT⟩ := Internal.active_position _ invariantT.registryIndexable member
    obtain ⟨v, atH, slashedEq, -, activeH⟩ := migrated_at upgraded atT
    replace activeH := activeH _ activeT
    change isActiveValidator w (getCurrentEpoch post) = true at activeT
    rw [epoch] at activeH
    have listT : t.state.validators.data.toList[n]? = some w := by simpa using atT
    have sameE : effectiveAt t n = effectiveAt ⟨.hegota, pre⟩ n :=
      effectiveAt_upgradeToPq upgraded n
    have sameB : actualBalanceAt t n = actualBalanceAt ⟨.hegota, pre⟩ n :=
      actualBalanceAt_upgradeToPq upgraded n
    rw [listT, Option.map_some, Option.getD_some]
    by_cases slashedW : w.slashed = true
    · -- A slashed active key is locked, since it is not yet withdrawable.
      have ordered := invariantT.exitsOrdered w (Array.mem_of_getElem? atT)
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeT
      have lockedW : locked w = w.effectiveBalance.toNat := by
        have open_ : getCurrentEpoch t.state < w.withdrawableEpoch :=
          UInt64.lt_of_lt_of_le activeT.2 ordered
        simp [locked, slashedW, open_]
      have bounded : slackAt t n ≤ w.effectiveBalance.toNat := by
        simp only [slackAt, effectiveAt, t, atT, Option.map_some, Option.getD_some]
        omega
      rw [lockedW]
      omega
    · have unslashedW : w.slashed = false := by simpa using slashedW
      have unslashedH : v.slashed = false := slashedEq ▸ unslashedW
      have lockedW : locked w = 0 := by simp [locked, unslashedW]
      rw [lockedW]
      by_cases inX : n ∈ activeSet x
      · -- A key active at `x` is charged its slack at `x` and its debits.
        simp only [inX, ↓reduceIte, Nat.add_zero]
        obtain ⟨u, atX, activeX⟩ := Internal.active_position x indexableX inX
        have unslashedX : u.slashed = false := by
          cases flag : u.slashed with
          | false => rfl
          | true =>
            obtain ⟨z, atZ, slashedZ⟩ := branch.slashedPersistence n u atX flag
            obtain rfl : z = v := Option.some.inj (atZ.symm.trans atH)
            simp [unslashedH] at slashedZ
        have walked := slack_le_of_run sharedW genesisW caps twoSlots delay branch electra heze
          small endEpoch replayed atX activeX atH activeH unslashedH
        have penalty : (events.map (Apriori.Internal.floorPenaltyDebit n)).sum =
            (events.map (Internal.unslashedPenaltyDebit x n)).sum := by
          congr 1
          refine List.map_congr_left fun e _ => ?_
          simp [Internal.unslashedPenaltyDebit, atX, unslashedX]
        simp only [slackAt, charge]
        omega
      · -- A key not active at `x` is within the downward band at `t`.
        simp only [inX, ↓reduceIte, Nat.zero_add]
        obtain ⟨b, read⟩ : ∃ b, post.balances.data[n]? = some b :=
          ⟨_, Array.getElem?_eq_getElem
            (by rw [matched]; exact (Array.getElem?_eq_some_iff.mp atT).1)⟩
        have down := hyst.down n w b atT read
        simp only [slackAt, effectiveAt, actualBalanceAt, t, atT, read, Option.map_some,
          Option.getD_some]
        omega
  have summed := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at summed
  -- The charged keys are among those active at `x`.
  have charged : ∑ n ∈ activeSet t, (if n ∈ activeSet x then charge n else 0) ≤
      ∑ n ∈ activeSet x, charge n := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun n member => (Finset.mem_filter.mp member).2)
      fun _ _ _ => Nat.zero_le _
  -- The locked keys are positions of the registry at `t`.
  have lockedLe : ∑ n ∈ activeSet t, (t.state.validators.data.toList[n]?.map locked).getD 0 ≤
      slashedLockedStake t := by
    rw [lockedSum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n member => ?_) fun _ _ _ => Nat.zero_le _
    obtain ⟨w, found, -⟩ := Internal.active_position _ invariantT.registryIndexable member
    simpa using (Array.getElem?_eq_some_iff.mp found).1
  -- The new keys add one band each.
  have fresh : ∑ n ∈ activeSet t, (if n ∈ activeSet x then 0 else preset.downwardBand) =
      ((activeSet t).filter (· ∉ activeSet x)).card * preset.downwardBand := by
    rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, Nat.zero_add]
  have freshLe := Nat.mul_le_mul_right preset.downwardBand count
  -- The loss budget covers the penalties and the partials.
  have budget : windowPenaltiesWith (config := config.withoutPq) true x high
        (driftHorizon x high + 1) + withdrawalBudgetWith (config := config.withoutPq) true x high ≤
      lossBudgetWith (config := config) true x high := by
    rw [← lossBudgetWith_withoutPq]
    exact Nat.le_add_left _ _
  change startSlack t ≤ _ + slashedLockedStake t
  omega

/-- The number of keys active at `x` with an effective balance below one increment. -/
def lightActiveCount (x : ForkedBeaconState preset) : Nat :=
  x.state.validators.data.toList.countP fun v =>
    isActiveValidator v (getCurrentEpoch x.state) &&
      decide (v.effectiveBalance.toNat < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- The number of keys slashed at `x` and not yet withdrawable at its epoch. -/
def slashedLockedCount (x : ForkedBeaconState preset) : Nat :=
  x.state.validators.data.toList.countP fun v =>
    v.slashed && decide (getCurrentEpoch x.state < v.withdrawableEpoch)

/-- A sum that adds `c` for each validator that meets `p` is `c` times their count. -/
private theorem sum_map_ite_eq_mul_countP (vs : List Validator) (p : Validator → Bool) (c : Nat) :
    (vs.map fun v => if p v then c else 0).sum = c * vs.countP p := by
  induction vs with
  | nil => simp
  | cons v rest ih =>
    by_cases h : p v
    · simp only [List.map_cons, List.sum_cons, h, ↓reduceIte, ih, List.countP_cons_of_pos h]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    · simp [h, ih, List.countP_cons_of_neg h]

open Classical in
/-- From Electra, the capped excess at the PQ entry state is at most that at `x` plus its growth.

The growth is the gain and loss budgets of the window, and one upward band per activation.

A key slashed at `x` adds at most one upward band.

A key that the branch slashes adds one upward band per increment of its stake at `x`.

Each key active at `x` with less than one increment adds one upward band. -/
theorem initialCappedExcess_le_growth_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) {s0 : Nat}
    -- The unslashed active indices of `x` that the branch slashes weigh at most `s0` at `x`.
    (few : Models.stake (indexWeight x.state)
      ((unslashedIndices x.state).filter ((tail.snoc (.slot crossing)).SlashingEvidenceAt ·)) ≤
        s0) :
    initialCappedExcess t ≤ initialCappedExcess x + gainBudgetWith (config := config) true x high +
      lossBudgetWith (config := config) true x high +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
          (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 *
        preset.upwardBand +
      preset.upwardBand * (s0 / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + lightActiveCount x +
        slashedLockedCount x) := by
  classical
  have count := fresh_card_le_of_enterPq shared tail genesis caps aligned twoSlots positive electra
    crossing early entered window
  obtain ⟨hyst, matched⟩ := hysteresis_of_enterPq (shared.append tail) genesis caps bands
    activation crossing early entered
  have invariantT := (run_justified_separated ((shared.append tail).snoc (.slot crossing))
    genesis).1
  have indexableX := (run_justified_separated shared genesis).1.registryIndexable
  -- The branch through the slot that enters PQ keeps the exits and the slashings.
  have keptPq := (tail.snoc (.slot crossing)).exitStep caps
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  subst same
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  have heze : Fork.hegota < .pq := by decide
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := getCurrentEpoch_upgradeToPq upgraded
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  let sharedW := shared.withoutPq twoSlots before
  let branch := (tail.withoutPq twoSlots early).snoc (.slot slot)
  obtain ⟨events, replayed⟩ := branch.balanceEvents_ok_any_fork high
  -- The release of the branch ends with a reserve cut, whose tokens the gain budget funds.
  obtain ⟨owned, final, cut, -, issued⟩ :=
    reserveCut_of_supported sharedW branch supported twoSlots electra replayed
  have loss := lossCorrection_le_lossBudgetWith sharedW branch supported twoSlots bands replayed
  rw [gainBudgetWith_withoutPq] at issued
  rw [lossBudgetWith_withoutPq] at loss
  obtain ⟨genesisW, -, -, -, -, endEpoch, -, -, pq⟩ := id supported
  let t : ForkedBeaconState preset := ⟨.pq, post⟩
  change ((activeSet t).filter (· ∉ activeSet x)).card ≤ _ at count
  let excessAt (u : ForkedBeaconState preset) (n : Nat) := Internal.potential u n - effectiveAt u n
  let capped (v : Validator) :=
    if v.slashed && decide (getCurrentEpoch x.state < v.withdrawableEpoch) then
      preset.upwardBand
    else 0
  -- The unslashed keys active at `x` that the branch slashes, read as positions.
  let named := ((unslashedIndices x.state).filter
    ((tail.snoc (.slot crossing)).SlashingEvidenceAt ·)).image UInt64.toNat
  let light (n : Nat) :=
    if effectiveAt x n < preset.EFFECTIVE_BALANCE_INCREMENT.toNat then preset.upwardBand else 0
  let charge (n : Nat) := if n ∈ named then
      preset.upwardBand * (effectiveAt x n / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) + light n
    else 0
  have atT : initialCappedExcess t = ∑ n ∈ activeSet t, excessAt t n :=
    Internal.active_sum_eq t invariantT.registryIndexable (excessAt t)
  have capsSum : preset.upwardBand * slashedLockedCount x =
      ∑ n ∈ Finset.range x.state.validators.data.toList.length,
        (x.state.validators.data.toList[n]?.map capped).getD 0 := by
    rw [← sum_map_eq_sum_range _ capped]
    exact (sum_map_ite_eq_mul_countP _ _ _).symm
  -- Each active key at `t` is charged its loss and tokens, a band, or its stake at `x`.
  have point : ∀ n ∈ activeSet t, excessAt t n ≤
      ((lossAt x events n + (Apriori.Internal.held owned n).card) +
        (if n ∈ activeSet x then 0 else preset.upwardBand)) +
      (x.state.validators.data.toList[n]?.map capped).getD 0 + charge n := by
    intro n member
    obtain ⟨w, atT, activeT⟩ := Internal.active_position _ invariantT.registryIndexable member
    obtain ⟨v, atH, slashedEq, -, activeH⟩ := migrated_at upgraded atT
    replace activeH := activeH _ activeT
    change isActiveValidator w (getCurrentEpoch post) = true at activeT
    rw [epoch] at activeH
    -- At `t` every key is within the bands, so its excess is at most the upward band.
    have within : excessAt t n ≤ preset.upwardBand := by
      obtain ⟨b, read⟩ : ∃ b, post.balances.data[n]? = some b :=
        ⟨_, Array.getElem?_eq_getElem
          (by rw [matched]; exact (Array.getElem?_eq_some_iff.mp atT).1)⟩
      simp only [excessAt, Internal.potential, effectiveAt, actualBalanceAt, t, atT, read,
        Option.map_some, Option.getD_some]
      by_cases below : w.effectiveBalance < withdrawalMaxEffectiveBalance preset .pq w
      · have up := hyst.up n w b atT read below
        omega
      · have atCap := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp below)
        omega
    by_cases inX : n ∈ activeSet x
    swap
    · -- A key not active at `x` is charged one band.
      simp only [inX, ↓reduceIte]
      omega
    obtain ⟨u, atX, activeX⟩ := Internal.active_position x indexableX inX
    have listX : x.state.validators.data.toList[n]? = some u := by simpa using atX
    rw [listX, Option.map_some, Option.getD_some]
    simp only [inX, ↓reduceIte, Nat.add_zero]
    have numeric := toNat_toUInt64_of_indexable indexableX (Array.getElem?_eq_some_iff.mp atX).1
    cases slashedX : u.slashed with
    | true =>
      -- A key slashed at `x` keeps its exit, so it was not withdrawable at `x`.
      have assigned := run_slashed_exit_assigned shared genesis caps delay n u atX slashedX
      have same := ((keptPq.withdrawal n u w atX atT).1 slashedX assigned).2.2
      have ordered := invariantT.exitsOrdered w (Array.mem_of_getElem? atT)
      have late : getCurrentEpoch t.state < w.withdrawableEpoch := by
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeT
        exact UInt64.lt_of_lt_of_le activeT.2 ordered
      have open_ : getCurrentEpoch x.state < u.withdrawableEpoch :=
        same ▸ UInt64.lt_of_le_of_lt keptPq.forward late
      -- Its excess is at most one upward band, which it is charged.
      have cappedU : capped u = preset.upwardBand := by
        simp [capped, slashedX, open_]
      rw [cappedU]
      omega
    | false =>
      have cappedU : capped u = 0 := by simp [capped, slashedX]
      rw [cappedU]
      cases slashedW : w.slashed with
      | true =>
        -- The branch slashed a key unslashed at `x`, so its index is named.
        have evidence := ((tail.snoc (.slot crossing)).slashed_evidenceAt n.toUInt64 w
          (by rw [numeric]; exact atT) slashedW).resolve_left fun ⟨z, atZ, flag⟩ => by
            rw [numeric, atX] at atZ
            cases atZ
            simp [slashedX] at flag
        have namedN : n ∈ named := by
          refine Finset.mem_image.mpr ⟨n.toUInt64, ?_, numeric⟩
          simp only [unslashedIndices, Finset.mem_filter, List.mem_toFinset]
          refine ⟨⟨(mem_getActiveValidatorIndices_of_indexable indexableX).mpr
            ⟨u, by rw [numeric]; exact atX, activeX⟩, u, by rw [numeric]; exact atX, slashedX⟩,
            evidence⟩
        simp only [charge, namedN, ↓reduceIte, light]
        by_cases heavy : effectiveAt x n < preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        · -- A light key is charged one band.
          simp only [heavy, ↓reduceIte]
          omega
        · -- A heavy key is charged at least one band, one per increment of its stake.
          simp only [heavy, ↓reduceIte, Nat.add_zero]
          rcases Nat.eq_zero_or_pos preset.EFFECTIVE_BALANCE_INCREMENT.toNat with zero | pos
          · have none : preset.upwardBand = 0 := by
              simp only [Preset.upwardBand, UInt64.toNat_div, zero, Nat.zero_div, Nat.zero_mul]
            omega
          · have one : 1 ≤ effectiveAt x n / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
              (Nat.le_div_iff_mul_le pos).mpr (by omega)
            have scaled := Nat.mul_le_mul_left preset.upwardBand one
            omega
      | false =>
        -- A key unslashed at both ends rises over its stake at `x` by the tokens it holds.
        have unslashedH : v.slashed = false := by rw [← slashedEq]; exact slashedW
        -- Its effective balance falls by at most its loss.
        have fall := effectiveFall_le_keyLoss_any_fork sharedW branch genesisW caps aligned pq.1
          high endEpoch replayed n.toUInt64 u v (by rw [numeric]; exact atX)
          (by rw [numeric]; exact atH) activeX activeH unslashedH
        rw [numeric] at fall
        have sameP := potential_upgradeToPq upgraded n
        have sameE := effectiveAt_upgradeToPq upgraded n
        set y : ForkedBeaconState preset := ⟨.hegota, pre⟩
        have lossEq : lossAt x events n = keyLoss x n events := by
          simp [lossAt, atX, activeX, slashedX]
        have supportedV : Apriori.Internal.SupportedAt (getCurrentEpoch pre) v :=
          ⟨unslashedH, .inl activeH⟩
        have effY : effectiveAt y n = v.effectiveBalance.toNat := by
          simp [effectiveAt, y, atH]
        have potentialY : Internal.potential y n = max v.effectiveBalance.toNat
            (min (actualBalanceAt y n) (withdrawalMaxEffectiveBalance preset y.fork v).toNat) := by
          simp [Internal.potential, y, atH]
        have rise : Internal.potential y n ≤
            effectiveAt x n + (Apriori.Internal.held owned n).card := by
          by_cases reference : Apriori.Internal.NewReference x n
          · -- A key with no exit at `x` holds tokens for its rise over its original.
            have unretired : n ∉ owned.retired := fun retired =>
              (cut.2.1 n retired v atH).1 _ (UInt64.le_refl _) supportedV
            have bound := cut.2.2.2.1 n reference unretired ⟨v, atH, .inl supportedV⟩
            have original := (cut.2.2.1 n).1
            omega
          · -- A key with an exit at `x` holds endpoint tokens for its rise over its stake.
            have exitSet : u.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => reference (by
              simp [Apriori.Internal.NewReference, atX, activeX, slashedX, far])
            have bound := cut.2.2.2.2.1 n u v atX activeX slashedX exitSet atH
              ⟨_, UInt64.le_refl _, supportedV⟩
            have inter := Finset.card_le_card (Finset.inter_subset_left
              (s₁ := Apriori.Internal.held owned n) (s₂ := owned.endpoint))
            rw [effY] at bound
            omega
        change Internal.potential t n - effectiveAt t n ≤ _
        rw [sameP, sameE]
        omega
  have summed := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at summed
  -- The losses fit the loss correction, and the tokens those that the cut issued.
  have losses := lossAt_sum_le indexableX events (activeSet t)
  have tokens := sum_held_le owned (activeSet t)
  -- The new keys add one band each.
  have fresh : ∑ n ∈ activeSet t, (if n ∈ activeSet x then 0 else preset.upwardBand) =
      ((activeSet t).filter (· ∉ activeSet x)).card * preset.upwardBand := by
    rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, Nat.zero_add]
  have freshLe := Nat.mul_le_mul_right preset.upwardBand count
  -- The caps are those of positions of the registry at `x`.
  have capsLe : ∑ n ∈ activeSet t, (x.state.validators.data.toList[n]?.map capped).getD 0 ≤
      preset.upwardBand * slashedLockedCount x := by
    rw [capsSum]
    refine Finset.sum_le_sum_of_ne_zero fun n _ nonzero => Finset.mem_range.mpr ?_
    by_contra outside
    exact nonzero (by simp [List.getElem?_eq_none (Nat.le_of_not_lt outside)])
  -- The slashed keys add their stake at `x`, in increments, or one band when it is light.
  have chargeLe : ∑ n ∈ activeSet t, charge n ≤
      preset.upwardBand * (s0 / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + lightActiveCount x) := by
    let slashedHere := (unslashedIndices x.state).filter
      ((tail.snoc (.slot crossing)).SlashingEvidenceAt ·)
    let lightHere := slashedHere.filter
      fun i => effectiveAt x i.toNat < preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    -- The charge is paid only by the named positions, which are the slashed indices.
    have restricted : ∑ n ∈ activeSet t, charge n ≤ ∑ i ∈ slashedHere,
        (preset.upwardBand * (effectiveAt x i.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) +
          light i.toNat) := by
      have imaged : ∑ n ∈ named, (preset.upwardBand *
            (effectiveAt x n / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) + light n) =
          ∑ i ∈ slashedHere, (preset.upwardBand *
            (effectiveAt x i.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) + light i.toNat) :=
        Finset.sum_image fun i _ j _ same => UInt64.toNat_inj.mp same
      rw [← imaged]
      simp only [charge]
      rw [Finset.sum_ite_mem]
      exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
    -- The increments of the stake are at most the increments of its sum.
    have increments := Apriori.Internal.sum_div_le slashedHere (fun i => effectiveAt x i.toNat)
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have weighed : ∑ i ∈ slashedHere, effectiveAt x i.toNat ≤ s0 := few
    have stake := Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) weighed
    -- The light slashed indices are positions of light active keys at `x`.
    have lights : ∑ i ∈ slashedHere, light i.toNat = lightHere.card * preset.upwardBand := by
      simp only [light]
      rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, Nat.add_zero]
    have counted : lightHere.card ≤ lightActiveCount x := by
      unfold lightActiveCount
      rw [countP_eq_card_positions, ← Finset.card_image_of_injective _ fun i j same =>
        UInt64.toNat_inj.mp same]
      refine Finset.card_le_card fun n member => ?_
      obtain ⟨i, chosen, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨inSlashed, isLight⟩ := Finset.mem_filter.mp chosen
      obtain ⟨inUnslashed, -⟩ := Finset.mem_filter.mp inSlashed
      obtain ⟨inActive, -⟩ := Finset.mem_filter.mp inUnslashed
      obtain ⟨v, found, active⟩ :=
        (mem_getActiveValidatorIndices_of_indexable indexableX).mp (List.mem_toFinset.mp inActive)
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using inside), ?_⟩
      have weight : effectiveAt x i.toNat = v.effectiveBalance.toNat := by
        simp [effectiveAt, found]
      simp only [Array.getElem?_toList, found, Option.any_some, active, Bool.true_and,
        decide_eq_true_eq]
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, lights] at restricted
    have scaled := Nat.mul_le_mul_left preset.upwardBand (increments.trans stake)
    have lighter := Nat.mul_le_mul_right preset.upwardBand counted
    rw [Nat.mul_add]
    rw [Nat.mul_comm (lightActiveCount x)] at lighter
    omega
  rw [atT, Nat.mul_add preset.upwardBand _ (slashedLockedCount x)]
  omega

open Apriori.Internal in
/-- From Electra, the slashable base at PQ entry is within that at `x` plus the gain budget. -/
theorem slashableBase_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    slashableBase t ≤ slashableBase x + gainBudgetWith (config := config) true x high := by
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  subst same
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  let sharedW := shared.withoutPq twoSlots before
  let branch := (tail.withoutPq twoSlots early).snoc (.slot slot)
  obtain ⟨genesisW, _, _, _, _, endEpoch, guardW, _, pq⟩ := id supported
  obtain ⟨events, replayed⟩ := branch.balanceEvents_ok_any_fork high
  have heze : Fork.hegota < .pq := by decide
  -- The base at the Heze state is the base at `x` and the funding credits of the branch.
  have base := run_base_bound sharedW genesisW branch caps electra delay pq.1
    (absurd · (Nat.not_le_of_lt heze)) (absurd · (Nat.not_le_of_lt heze)) high endEpoch replayed
  rw [fundCredit_sum] at base
  -- The rewards and the sync credits fit the issuance, and the deposits the carry and the flow.
  have issued := issuance_electraWith sharedW branch high true supported twoSlots electra replayed
  have deposited := depositExits_provedWith sharedW branch high supported twoSlots electra events
    replayed
  -- The slashing credits are the other credits, which fit the whistleblower allowance.
  have other := otherCredit_le_allowanceAtWith_electra sharedW genesisW branch caps aligned electra
    true (fun off => absurd off (by decide)) pq.1 pq.sharedKeys pq.2.2.1 pq.2.2.2 twoSlots high
    endEpoch guardW replayed issued (Nat.le_of_add_right_le deposited)
  rw [otherCredit_sum_electra sharedW branch genesisW pq.1 pq.2.2.1 pq.2.2.2 electra delay
    replayed] at other
  change slashCredits events ≤ whistleblowerAllowanceAtWith (config := config.withoutPq) true x high
    at other
  have upgrade := slashableBase_upgradeToPq_le upgraded
  -- The gain budget holds the carry, the flow, the issuance and the allowance.
  have gain : fundingCarry x + ((List.range (driftHorizon x high + 1)).map
        (exitFlowAtWith (config := config.withoutPq) true x high)).sum +
      windowIssuanceWith (config := config.withoutPq) true x high +
      whistleblowerAllowanceAtWith (config := config.withoutPq) true x high ≤
      gainBudgetWith (config := config) true x high := by
    rw [← gainBudgetWith_withoutPq]
    unfold gainBudgetWith activationBudgetWith creditBudgetWith
    omega
  omega

end EthLib.Consensus.DirectSafety
