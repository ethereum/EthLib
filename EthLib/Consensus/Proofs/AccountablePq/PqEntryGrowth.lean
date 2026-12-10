module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
public import EthLib.Consensus.Proofs.AccountablePq.PqEntrySlashed
-- The proofs use private lemmas: the slashing non-debit, the floor walk and the window budgets.
import all EthLib.Consensus.Proofs.DirectSafety.IntervalBounds
import all EthLib.Consensus.Proofs.DirectSafety.LeakFloor
import all EthLib.Consensus.Proofs.DirectSafety.LossBudgetFork
import all EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
-- They also use the private hysteresis at the PQ entry state, counts and upgrade facts.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryCount
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade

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

The slashed keys add at most their stake. -/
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
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    startSlack t ≤ startSlack x + lossBudgetWith (config := config) true x high +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
          (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 *
        preset.downwardBand +
      slashedLockedStake t := by
  -- The bound needs neither the positive delay nor the margin before the far future.
  clear delay below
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

/-- From Electra, the capped excess at the PQ entry state is at most that at `x` plus its growth.

The growth is the gain budget of the window and one upward band per activation of the window. -/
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
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    initialCappedExcess t ≤ initialCappedExcess x + gainBudgetWith (config := config) true x high +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
          (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 *
        preset.upwardBand := by
  sorry

/-- From Electra, the slashable base at the PQ entry state is at most a sum of four terms.

They are the last ceiling of the window, the base at `x`, the gain budget, and the funding.

The funding is the unassigned stake and the deposit carry at `x`, and the deposit cap per epoch. -/
theorem slashableBase_le_of_enterPq {g x s t : ForkedBeaconState preset}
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
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    slashableBase t ≤
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) + slashableBase x +
        gainBudgetWith (config := config) true x high +
        (unassignedPreStake x + fundingCarry x +
          depositCapFor config true * driftHorizon x high) := by
  sorry

end EthLib.Consensus.DirectSafety
