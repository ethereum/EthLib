module

public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.Upgrade
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Transition.ForkBoundary

/-!
# Proofs: the state transition across a fork boundary

An upgrade moves the state to the next consensus fork of the fork schedule.

Before the first slot of the next fork epoch, the slots and blocks run as in one fork.

The fork of the state never moves back.

A valid block ran on the state of its own fork, at its slot, and that fork is a consensus fork.

Each upgrade keeps the invariant that each valid block keeps, and the finalized checkpoint.

So the invariant holds across fork boundaries, and the finalized epoch never decreases there.

When the upgrades due at a slot succeed, no upgrade is due after them.

So at the first slot of an epoch, the state that the upgrades reach has no fork that starts then.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An upgrade moves the state to the next consensus fork of the fork schedule. -/
theorem upgradeNext_fork {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    (config.nextConsensusFork pre.fork).map Prod.fst = some post.val.fork := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed <;>
    (obtain ⟨_, -, rfl⟩ := computed; rfl)

/-- An upgrade succeeds only from a fork before PQ, since PQ has no next fork. -/
theorem fork_lt_pq_of_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) : pre.fork < .pq := by
  obtain ⟨fork, state⟩ := pre
  show fork < .pq
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed <;>
    decide

/-- An upgrade reaches PQ only from Heze, through the upgrade to PQ. -/
theorem upgradeNext_cases {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) :
    post.val.fork < .pq ∨ ∃ (s : BeaconState preset .hegota) (t : BeaconState preset .pq),
      pre = ⟨.hegota, s⟩ ∧ post.val = ⟨.pq, t⟩ ∧ upgradeToPq config s = .ok t := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case hegota =>
    obtain ⟨t, upgraded, rfl⟩ := ok
    exact .inr ⟨state, t, rfl, rfl, upgraded⟩
  all_goals
    obtain ⟨_, _, rfl⟩ := ok
    exact .inl (by dsimp only; decide)

/-- With no upgrade due, the state stays as it is. -/
theorem processUpgrades_of_not_due {forked : ForkedBeaconState preset}
    (notDue : upgradeDue config forked = false) :
    processUpgrades config checks forked = .ok forked := by
  rw [processUpgrades]
  simp [notDue, pure, Except.pure]

/-- Away from the first slot of an epoch, no upgrade is due. -/
theorem upgradeDue_of_not_first {forked : ForkedBeaconState preset}
    (inside : forked.state.slot % preset.SLOTS_PER_EPOCH ≠ 0) :
    upgradeDue config forked = false := by
  simp [upgradeDue, inside]

/-- The upgrades never move the state to an earlier fork. -/
theorem processUpgrades_fork_le {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    forked.fork ≤ after.fork := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    -- One upgrade moves to a later fork, and the rest never move back.
    obtain ⟨step, -, rest⟩ := bind_ok_iff.mp computed
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le step.property (more step rest))
  | case2 forked _ =>
    cases computed
    exact Nat.le_refl _

/-- Upgrades that end no later than the fork they start from leave the state as it is. -/
theorem processUpgrades_eq_of_fork_le {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    (stays : after.fork ≤ forked.fork) : after = forked := by
  rw [processUpgrades] at computed
  split at computed
  · obtain ⟨next, -, rest⟩ := bind_ok_iff.mp computed
    exact absurd (Nat.lt_of_lt_of_le next.property
      (Nat.le_trans (processUpgrades_fork_le rest) stays)) (Nat.lt_irrefl _)
  · cases computed
    rfl

/-- From PQ, the upgrades leave the state as it is.

PQ has no next fork, and an upgrade from PQ or later is an error. -/
theorem processUpgrades_eq_of_pq_le {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) (late : .pq ≤ forked.fork) :
    after = forked := by
  rw [processUpgrades] at computed
  split at computed
  · obtain ⟨next, nextOk, -⟩ := bind_ok_iff.mp computed
    obtain ⟨fork, state⟩ := forked
    -- The upgrade from a fork at PQ or later is an error.
    cases fork <;> first
      | exact absurd late (by dsimp only; decide)
      | (simp only [upgradeNext] at nextOk; cases nextOk)
  · cases computed
    rfl

/-- Before the first slot of the next fork epoch, no upgrade is due. -/
theorem upgradeDue_of_before {forked : ForkedBeaconState preset}
    (before : ∀ next ∈ config.nextConsensusFork forked.fork,
      forked.state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    upgradeDue config forked = false := by
  unfold upgradeDue
  cases scheduled : config.nextConsensusFork forked.fork with
  | none => simp
  | some next =>
    have early := before next scheduled
    simp only [Option.any_some, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine .inr fun same => ?_
    -- The epoch of the slot is its quotient by the epoch length, which stays below the fork epoch.
    have : (computeEpochAtSlot preset forked.state.slot).toNat < next.2.toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rw [same] at this
    exact Nat.lt_irrefl _ this

/-- Before the first slot of the next fork epoch, one slot runs as in the fork of the state. -/
theorem advanceSlotAcross_of_before {fork : Fork} {state : BeaconState preset fork}
    (before : ∀ next ∈ config.nextConsensusFork fork,
      state.slot.toNat + 1 < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    advanceSlotAcross config checks ⟨fork, state⟩ =
      (advanceSlot config checks state).map (ForkedBeaconState.mk fork) := by
  unfold advanceSlotAcross
  cases advanced : advanceSlot config checks state with
  | error => rfl
  | ok after =>
    have notDue : upgradeDue config (⟨fork, after⟩ : ForkedBeaconState preset) = false :=
      upgradeDue_of_before fun next scheduled => by
        rw [show after.slot.toNat = state.slot.toNat + 1 from advanceSlot_slot advanced]
        exact before next scheduled
    simp [bind, Except.bind, Except.map, processUpgrades_of_not_due notDue]

/-- Before the first slot of the next fork epoch, the slots run as in the fork of the state. -/
theorem processSlotsAcross_of_before {fork : Fork} {state : BeaconState preset fork}
    {slot : Slot}
    (before : ∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    processSlotsAcross config checks ⟨fork, state⟩ slot =
      (processSlots config checks state slot).map (ForkedBeaconState.mk fork) := by
  have loop : ∀ (count : Nat) (state : BeaconState preset fork),
      state.slot.toNat + count ≤ slot.toNat →
      advanceSlotsAcross config checks count ⟨fork, state⟩ =
        (advanceSlots config checks count state).map (ForkedBeaconState.mk fork) := by
    intro count
    induction count with
    | zero => intro state _; rfl
    | succ count more =>
      intro state within
      simp only [advanceSlotsAcross, advanceSlots]
      rw [advanceSlotAcross_of_before fun next scheduled => by
        have := before next scheduled
        omega]
      cases advanced : advanceSlot config checks state with
      | error => rfl
      | ok after =>
        have := advanceSlot_slot advanced
        simp [bind, Except.bind, Except.map, more after (by omega)]
  unfold processSlotsAcross processSlots
  by_cases later : state.slot < slot
  · have := UInt64.lt_iff_toNat_lt.mp later
    simp [ensure, later, bind, Except.bind,
      loop (slot.toNat - state.slot.toNat) state (by omega)]
  · simp [ensure, later, bind, Except.bind, Except.map]

/-- Some count of slots with their upgrades keeps a relation that each such slot keeps. -/
theorem relation_of_advanceSlotsAcross
    (R : ForkedBeaconState preset → ForkedBeaconState preset → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slot : ∀ {s t : ForkedBeaconState preset}, advanceSlotAcross config checks s = .ok t →
      R s t) :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok after → R forked after
  | 0, forked, after, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ refl forked
  | count + 1, forked, after, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact trans (slot nextOk) (relation_of_advanceSlotsAcross R refl trans slot rest)

/-- Some count of slots with their upgrades keeps a property that each such slot keeps. -/
theorem invariant_of_advanceSlotsAcross (P : ForkedBeaconState preset → Prop)
    (slot : ∀ {s t : ForkedBeaconState preset}, P s → advanceSlotAcross config checks s = .ok t →
      P t)
    {count : Nat} {forked after : ForkedBeaconState preset} (holds : P forked)
    (computed : advanceSlotsAcross config checks count forked = .ok after) : P after :=
  relation_of_advanceSlotsAcross (fun s t => P s → P t) (fun _ => id) (fun one two => two ∘ one)
    (fun ok held => slot held ok) computed holds

/-- Moving across forks gives a state exactly when the slot is later and the slot steps give it. -/
theorem processSlotsAcross_ok_iff {forked after : ForkedBeaconState preset} {slot : Slot} :
    processSlotsAcross config checks forked slot = .ok after ↔
      forked.state.slot < slot ∧
        advanceSlotsAcross config checks (slot.toNat - forked.state.slot.toNat) forked =
          .ok after := by
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff]
  exact ⟨fun ⟨_, later, advanced⟩ => ⟨later, advanced⟩,
    fun ⟨later, advanced⟩ => ⟨(), later, advanced⟩⟩

/-- A valid block ran on the state of its own fork, advanced to its slot. -/
theorem stateTransitionAcross_ok {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    -- The transition across fork boundaries applies the block to `forked` and gives `after`.
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    -- The slots up to the slot of the block, with their upgrades, reach a state at its fork.
    ∃ advanced, processSlotsAcross config checks forked signed.message.slot =
        .ok ⟨fork, advanced⟩ ∧
      -- The block applies to that state and gives `after`.
      applySignedBlock config checks engine advanced signed validateResult = .ok after := by
  simp only [stateTransitionAcross, bind_ok_iff] at computed
  obtain ⟨⟨fork', advanced⟩, slotsOk, applied⟩ := computed
  by_cases same : fork' = fork ∧ fork.consensus = fork
  · obtain ⟨rfl, consensus⟩ := same
    simp only [consensus, and_self, ↓reduceDIte] at applied
    exact ⟨advanced, slotsOk, applied⟩
  · simp [same, throw, throwThe, MonadExceptOf.throw] at applied

/-- When the next slot is not the first of an epoch, one slot runs as in the fork of the state. -/
theorem advanceSlotAcross_of_not_first {fork : Fork} {state : BeaconState preset fork}
    (inside : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0) :
    advanceSlotAcross config checks ⟨fork, state⟩ =
      (advanceSlot config checks state).map (ForkedBeaconState.mk fork) := by
  unfold advanceSlotAcross
  cases advanced : advanceSlot config checks state with
  | error => rfl
  | ok after =>
    have notDue : upgradeDue config (⟨fork, after⟩ : ForkedBeaconState preset) = false :=
      upgradeDue_of_not_first fun zero => inside (by
        have := congrArg UInt64.toNat zero
        rw [UInt64.toNat_mod, advanceSlot_slot advanced] at this
        simpa using this)
    simp [bind, Except.bind, Except.map, processUpgrades_of_not_due notDue]

/-- A block one slot after its state, away from the first slot of an epoch, crosses no upgrade. -/
theorem stateTransitionAcross_of_next_slot {fork : Fork} {engine : ExecutionEngine preset fork}
    {state : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (consensus : fork.consensus = fork)
    (next : signed.message.slot.toNat = state.slot.toNat + 1)
    (inside : signed.message.slot.toNat % preset.SLOTS_PER_EPOCH.toNat ≠ 0) :
    stateTransitionAcross config checks engine ⟨fork, state⟩ signed validateResult =
      stateTransition config checks engine state signed validateResult := by
  have later : state.slot < signed.message.slot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have step := advanceSlotAcross_of_not_first (config := config) (checks := checks)
    (state := state) (by rw [← next]; exact inside)
  have slots : processSlotsAcross config checks ⟨fork, state⟩ signed.message.slot =
      (processSlots config checks state signed.message.slot).map (ForkedBeaconState.mk fork) := by
    unfold processSlotsAcross processSlots
    simp only [ensure, later, ↓reduceIte, show signed.message.slot.toNat - state.slot.toNat = 1 by
      omega, advanceSlotsAcross, advanceSlots, step]
    cases advanceSlot config checks state <;>
      simp [bind, Except.bind, Except.map, pure, Except.pure]
  unfold stateTransitionAcross stateTransition
  rw [slots]
  cases processSlots config checks state signed.message.slot <;>
    simp [bind, Except.bind, Except.map, consensus]

/-- The slots never move the state to an earlier fork. -/
theorem advanceSlotsAcross_fork_le :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok after → forked.fork ≤ after.fork
  | 0, _, _, computed => by
    cases computed
    exact Nat.le_refl _
  | count + 1, forked, after, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨middle, step, rest⟩ := computed
    simp only [advanceSlotAcross, bind_ok_iff] at step
    obtain ⟨_, -, upgraded⟩ := step
    have first := processUpgrades_fork_le upgraded
    exact Nat.le_trans first (advanceSlotsAcross_fork_le rest)

/-- Slots that end at the fork they start from run as in that fork, with no upgrade. -/
theorem processSlotsAcross_same {fork : Fork} {state after : BeaconState preset fork}
    {slot : Slot}
    (computed : processSlotsAcross config checks ⟨fork, state⟩ slot = .ok ⟨fork, after⟩) :
    processSlots config checks state slot = .ok after := by
  have loop : ∀ (count : Nat) (state after : BeaconState preset fork),
      advanceSlotsAcross config checks count ⟨fork, state⟩ = .ok ⟨fork, after⟩ →
        advanceSlots config checks count state = .ok after := by
    intro count
    induction count with
    | zero =>
      intro state after computed
      simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq,
        ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at computed
      subst computed
      rfl
    | succ count more =>
      intro state after computed
      simp only [advanceSlotsAcross, bind_ok_iff] at computed
      obtain ⟨middle, step, rest⟩ := computed
      simp only [advanceSlotAcross, bind_ok_iff] at step
      obtain ⟨advanced, advancedOk, upgraded⟩ := step
      -- The fork of the middle state lies between the fork of the state and itself.
      have stays := advanceSlotsAcross_fork_le rest
      obtain rfl := processUpgrades_eq_of_fork_le upgraded stays
      simp only [advanceSlots, advancedOk, bind, Except.bind]
      exact more advanced after rest
  unfold processSlotsAcross at computed
  unfold processSlots
  by_cases later : state.slot < slot
  · simp only [ensure, later, ↓reduceIte, bind, Except.bind] at computed ⊢
    exact loop _ state after computed
  · simp [ensure, later, bind, Except.bind] at computed

/-- A block on a state of its own fork ran the transition of that fork, with no upgrade.

The block is of the fork that the state has after its slots, and upgrades only move forward. -/
theorem stateTransition_of_stateTransitionAcross {fork : Fork}
    {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {after : BeaconState preset fork}
    (computed :
      stateTransitionAcross config checks engine ⟨fork, state⟩ signed validateResult = .ok after) :
    stateTransition config checks engine state signed validateResult = .ok after := by
  obtain ⟨advanced, slots, applied⟩ := stateTransitionAcross_ok computed
  simp only [stateTransition, processSlotsAcross_same slots, bind, Except.bind]
  exact applied

/-- A valid block is of a consensus fork, so never of BPO1 to BPO5 nor of the execution layer alone.

The check of its fork rejects every other fork, whatever the state. -/
theorem stateTransitionAcross_consensus {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    fork.consensus = fork := by
  simp only [stateTransitionAcross, bind_ok_iff] at computed
  obtain ⟨⟨fork', advanced⟩, -, applied⟩ := computed
  by_cases same : fork' = fork ∧ fork.consensus = fork
  · exact same.2
  · simp [same, throw, throwThe, MonadExceptOf.throw] at applied

/-- Before the first slot of the next fork epoch, the transition is that of a consensus fork. -/
theorem stateTransitionAcross_of_before {fork : Fork} {engine : ExecutionEngine preset fork}
    {state : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (consensus : fork.consensus = fork)
    (before : ∀ next ∈ config.nextConsensusFork fork,
      signed.message.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    stateTransitionAcross config checks engine ⟨fork, state⟩ signed validateResult =
      stateTransition config checks engine state signed validateResult := by
  unfold stateTransitionAcross stateTransition
  rw [processSlotsAcross_of_before before]
  cases processSlots config checks state signed.message.slot <;>
    simp [bind, Except.bind, Except.map, consensus]

/-! ## The invariant across fork boundaries -/

/-- Each upgrade is an upgrade frame. -/
theorem upgradeFrame_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    UpgradeFrame config pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToAltair upgraded
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact upgradeFrame_carryFields state _ (by dsimp only; decide)
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToElectra upgraded
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToFulu upgraded
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToGloas upgraded
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToHeze upgraded
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToPq upgraded
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- Each upgrade keeps the size of the registry. -/
theorem upgradeNext_validators_size_eq {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) :
    t.val.state.validators.data.size = s.state.validators.data.size := by
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact congrArg Array.size (upgradeToAltair_spec upgraded).1
  · subst ok; rfl
  · subst ok; rfl
  · subst ok; rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact (upgradeToElectra_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact congrArg Array.size (upgradeToFulu_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact congrArg Array.size (upgradeToGloas_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact upgradeToPq_validators_size upgraded

/-- An upgrade keeps the invariant and the finalized checkpoint. -/
theorem upgradeNext_invariant {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : Invariant pre.state) (computed : upgradeNext config checks pre = .ok post) :
    Invariant post.val.state ∧
      post.val.state.finalizedCheckpoint = pre.state.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeNext computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrades due at a slot keep a property of states that each due upgrade keeps. -/
theorem processUpgrades_induction_due {property : ForkedBeaconState preset → Prop}
    (step : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      upgradeDue config pre = true → property pre → upgradeNext config checks pre = .ok post →
        property post.val)
    {forked after : ForkedBeaconState preset} (holds : property forked)
    (computed : processUpgrades config checks forked = .ok after) : property after := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    exact more next (step due holds nextOk) rest
  | case2 forked _ =>
    cases computed
    exact holds

/-- The upgrades due at a slot keep a property of states that each upgrade keeps. -/
theorem processUpgrades_induction {property : ForkedBeaconState preset → Prop}
    (step : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      property pre → upgradeNext config checks pre = .ok post → property post.val)
    {forked after : ForkedBeaconState preset} (holds : property forked)
    (computed : processUpgrades config checks forked = .ok after) : property after :=
  processUpgrades_induction_due (fun _ => step) holds computed

/-- A span from fork `first` to fork `last` does not cross into PQ.

It ends before PQ, or it starts at PQ.

For forks in order, both ends are then on the same side of PQ. -/
abbrev PqUncrossed (first last : Fork) : Prop := last < .pq ∨ .pq ≤ first

/-- A span that ends before PQ does not cross into PQ. -/
theorem PqUncrossed.of_lt_pq {first last : Fork} (early : last < .pq) : PqUncrossed first last :=
  .inl early

/-- A span that starts at PQ does not cross into PQ. -/
theorem PqUncrossed.of_pq_le {first last : Fork} (late : .pq ≤ first) : PqUncrossed first last :=
  .inr late

/-- A span inside one fork does not cross into PQ. -/
theorem PqUncrossed.refl (fork : Fork) : PqUncrossed fork fork :=
  Nat.lt_or_ge _ _

/-- The end of a span that does not cross into PQ does not cross into PQ. -/
theorem PqUncrossed.suffix {first middle last : Fork} (within : PqUncrossed first last)
    (one : first ≤ middle) : PqUncrossed middle last := by
  rcases within with early | late
  · exact .inl early
  · exact .inr (Nat.le_trans late one)

/-- The start of a span that does not cross into PQ does not cross into PQ. -/
theorem PqUncrossed.prefix {first middle last : Fork} (within : PqUncrossed first last)
    (two : middle ≤ last) : PqUncrossed first middle := by
  rcases within with early | late
  · exact .inl (Nat.lt_of_le_of_lt two early)
  · exact .inr late

/-- Two forks in order split a span that does not cross into PQ into two such spans. -/
theorem within_pq_split {first middle last : Fork} (one : first ≤ middle) (two : middle ≤ last)
    (within : PqUncrossed first last) : PqUncrossed first middle ∧ PqUncrossed middle last :=
  ⟨within.prefix two, within.suffix one⟩

/-- A property that each upgrade to a fork before PQ keeps holds after the upgrades of a slot.

The upgrades must not cross into PQ: they end before PQ, or start at PQ and so do nothing. -/
theorem processUpgrades_induction_within {property : ForkedBeaconState preset → Prop}
    (step : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      property pre → upgradeNext config checks pre = .ok post → post.val.fork < .pq →
        property post.val)
    {forked after : ForkedBeaconState preset} (holds : property forked)
    (computed : processUpgrades config checks forked = .ok after)
    (within : PqUncrossed forked.fork after.fork) : property after := by
  -- Each upgrade starts before PQ, so none runs from a state at PQ.
  obtain ⟨-, carried⟩ := processUpgrades_induction
    (property := fun upgraded => forked.fork ≤ upgraded.fork ∧
      (PqUncrossed forked.fork upgraded.fork → property upgraded))
    (fun {pre post} ⟨forward, held⟩ (stepOk : upgradeNext config checks pre = .ok post) => by
      have start := fork_lt_pq_of_upgradeNext stepOk
      refine ⟨Nat.le_trans forward (Nat.le_of_lt post.property), fun early => ?_⟩
      rcases early with early | late
      · exact step (held (.inl (Nat.lt_trans post.property early))) stepOk early
      · exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans late forward) start) (Nat.lt_irrefl _))
    ⟨Nat.le_refl _, fun _ => holds⟩ computed
  exact carried within

/-- An upgrade keeps a property of the states from Gloas that the upgrade to Gloas establishes.

The upgrade to Heze must keep the property, and the upgrade must end before PQ. -/
private theorem upgradeNext_fromGloas
    -- A property of the states from Gloas.
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    -- The upgrade to Gloas establishes it.
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    -- The upgrade to Heze keeps it.
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    -- The state `pre` is of any fork.
    {pre : ForkedBeaconState preset}
    -- The state `post` is of a later fork than `pre`.
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The property holds at `pre` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ pre.fork, property _ pre.state gloas)
    -- The next upgrade takes `pre` to `post`.
    (computed : Consensus.upgradeNext config checks pre = .ok post)
    -- The upgrade ends before PQ.
    (early : post.val.fork < .pq) :
    -- The property holds at `post` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ post.val.fork, property _ post.val.state gloas := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- Only the upgrades to Gloas and to Heze reach a fork from Gloas and before PQ.
  all_goals first
    | (subst computed; intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | (intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
        | exact fun _ => toGloas upgraded
        | exact fun _ => toHeze (holds (Nat.le_refl _)) upgraded
        | exact absurd early (Nat.lt_irrefl _))

/-- Upgrades due at a slot that do not cross into PQ keep a property of the states from Gloas. -/
theorem processUpgrades_fromGloas
    -- A property of the states from Gloas.
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    -- The upgrade to Gloas establishes it.
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    -- The upgrade to Heze keeps it.
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    {forked after : ForkedBeaconState preset}
    -- The property holds at `forked` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ forked.fork, property _ forked.state gloas)
    -- The upgrades due at the slot of `forked` take it to `after`.
    (computed : Consensus.processUpgrades config checks forked = .ok after)
    -- The upgrades do not cross into PQ.
    (within : PqUncrossed forked.fork after.fork) :
    -- The property holds at `after` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ after.fork, property _ after.state gloas :=
  processUpgrades_induction_within
    (property := fun upgraded => ∀ gloas : .glamsterdam ≤ upgraded.fork,
      property _ upgraded.state gloas)
    (fun held stepOk early => upgradeNext_fromGloas toGloas toHeze held stepOk early) holds
    computed within

/-- The upgrades due at a slot keep the slot. -/
theorem processUpgrades_slot {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    after.state.slot = forked.state.slot :=
  processUpgrades_induction (property := fun state => state.state.slot = forked.state.slot)
    (fun same stepOk => (upgradeFrame_upgradeNext stepOk).slot.trans same) rfl computed

/-- The upgrades due at a slot keep the number of validators. -/
theorem processUpgrades_validators_size {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    after.state.validators.data.size = forked.state.validators.data.size :=
  processUpgrades_induction
    (property := fun upgraded =>
      upgraded.state.validators.data.size = forked.state.validators.data.size)
    (fun same stepOk => (upgradeNext_validators_size_eq stepOk).trans same) rfl computed

/-- The upgrades due at a slot keep the invariant and the finalized checkpoint. -/
theorem processUpgrades_invariant {forked after : ForkedBeaconState preset}
    (holds : Invariant forked.state)
    (computed : processUpgrades config checks forked = .ok after) :
    Invariant after.state ∧ after.state.finalizedCheckpoint = forked.state.finalizedCheckpoint := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    obtain ⟨step, stepOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨stepHolds, stepFinalized⟩ := upgradeNext_invariant holds stepOk
    obtain ⟨afterHolds, afterFinalized⟩ := more step stepHolds rest
    exact ⟨afterHolds, afterFinalized.trans stepFinalized⟩
  | case2 forked _ =>
    cases computed
    exact ⟨holds, rfl⟩

/-- One slot, with the upgrades due at the slot it reaches, keeps the invariant.

The finalized epoch does not decrease. -/
theorem advanceSlotAcross_invariant {forked after : ForkedBeaconState preset}
    (holds : Invariant forked.state)
    (computed : advanceSlotAcross config checks forked = .ok after) :
    Invariant after.state ∧
      forked.state.finalizedCheckpoint.epoch ≤ after.state.finalizedCheckpoint.epoch := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  obtain ⟨advancedHolds, first⟩ := advanceSlot_invariant holds advancedOk
  obtain ⟨afterHolds, same⟩ := processUpgrades_invariant advancedHolds upgraded
  exact ⟨afterHolds, same ▸ first⟩

theorem advanceSlotsAcross_invariant :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset}, Invariant forked.state →
      advanceSlotsAcross config checks count forked = .ok after →
      Invariant after.state ∧
        forked.state.finalizedCheckpoint.epoch ≤ after.state.finalizedCheckpoint.epoch :=
  fun holds computed =>
    relation_of_advanceSlotsAcross (fun s t => Invariant s.state → Invariant t.state ∧
        s.state.finalizedCheckpoint.epoch ≤ t.state.finalizedCheckpoint.epoch)
      (fun _ holds => ⟨holds, UInt64.le_refl _⟩)
      (fun one two holds =>
        let ⟨middleHolds, first⟩ := one holds
        let ⟨lastHolds, second⟩ := two middleHolds
        ⟨lastHolds, UInt64.le_trans first second⟩)
      (fun ok holds => advanceSlotAcross_invariant holds ok) computed holds

/-- Advancing to a later slot, with the upgrades on the way, keeps the invariant.

The finalized epoch does not decrease. -/
theorem processSlotsAcross_invariant {forked after : ForkedBeaconState preset} {slot : Slot}
    (holds : Invariant forked.state)
    (computed : processSlotsAcross config checks forked slot = .ok after) :
    Invariant after.state ∧
      forked.state.finalizedCheckpoint.epoch ≤ after.state.finalizedCheckpoint.epoch :=
  advanceSlotsAcross_invariant holds (processSlotsAcross_ok_iff.mp computed).2

/-- A run of slots ends that many slots after its first state. -/
theorem advanceSlotsAcross_slot :
    ∀ (count : Nat) {forked next : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok next →
      next.state.slot.toNat = forked.state.slot.toNat + count
  | 0, forked, next, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | count + 1, forked, next, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp reachedOk
    have reachedSlot : reached.state.slot.toNat = forked.state.slot.toNat + 1 := by
      rw [processUpgrades_slot upgraded]
      exact advanceSlot_slot advancedOk
    rw [advanceSlotsAcross_slot count rest, reachedSlot]
    omega

/-- Advancing to a slot across the upgrades succeeds only for a later slot, and ends at it. -/
theorem processSlotsAcross_slot {forked after : ForkedBeaconState preset} {slot : Slot}
    (computed : processSlotsAcross config checks forked slot = .ok after) :
    forked.state.slot < slot ∧ after.state.slot = slot := by
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, later, advanced⟩ := computed
  refine ⟨later, UInt64.toNat_inj.mp ?_⟩
  rw [advanceSlotsAcross_slot _ advanced]
  have := UInt64.lt_iff_toNat_lt.mp later
  omega

/-- Advancing to a later slot never moves the state to an earlier fork. -/
theorem processSlotsAcross_fork_le {forked after : ForkedBeaconState preset} {slot : Slot}
    (computed : processSlotsAcross config checks forked slot = .ok after) :
    forked.fork ≤ after.fork := by
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, advanced⟩ := computed
  exact advanceSlotsAcross_fork_le advanced

/-- Each valid block keeps the invariant, from a state that may be of an earlier fork.

The upgrades on the way to the slot of the block keep it too.

The finalized epoch never decreases. -/
theorem stateTransitionAcross_invariant {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork} (holds : Invariant forked.state)
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    Invariant after ∧ forked.state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch := by
  obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok computed
  obtain ⟨advancedHolds, first⟩ := processSlotsAcross_invariant holds slotsOk
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have blockOk := run.processedOk
  have frame := frame_processBlock blockOk
  refine ⟨frame.invariant advancedHolds, ?_⟩
  rw [frame.finalized]
  exact first

/-! ## Every upgrade due at a slot -/

/-- When the upgrades succeed, no upgrade is due at the state they reach. -/
theorem processUpgrades_upgradeDue {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    upgradeDue config after = false := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    obtain ⟨next, _, rest⟩ := bind_ok_iff.mp computed
    exact more next rest
  | case2 forked notDue =>
    cases computed
    simpa using notDue

/--
Consider upgrades that succeed at the first slot of an epoch.

The next fork of the state they reach does not start at that epoch.

So the upgrades do not stop early when several forks share the epoch.
-/
theorem processUpgrades_nextConsensusFork_ne {forked after : ForkedBeaconState preset} {next : Fork}
    {epoch : Epoch} (computed : processUpgrades config checks forked = .ok after)
    (scheduled : config.nextConsensusFork after.fork = some (next, epoch))
    (first : forked.state.slot % preset.SLOTS_PER_EPOCH = 0) :
    computeEpochAtSlot preset forked.state.slot ≠ epoch := by
  have done := processUpgrades_upgradeDue computed
  simpa [upgradeDue, scheduled, processUpgrades_slot computed, first] using done

/-- Successful upgrades leave the state unchanged if the fork does not advance.

The same holds from Fulu when the result is before Gloas. -/
theorem processUpgrades_eq_of_window {z z' : ForkedBeaconState preset}
    (ok : processUpgrades config checks z = .ok z')
    (stable : z'.fork ≤ z.fork ∨ (.fusaka ≤ z.fork ∧ z'.fork < .glamsterdam)) : z' = z := by
  rcases stable with fixed | ⟨fulu, early⟩
  · exact processUpgrades_eq_of_fork_le ok fixed
  · have stays : z'.fork ≤ z.fork := by
      rw [processUpgrades] at ok
      split at ok
      · obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
        have later := processUpgrades_fork_le rest
        have reached : Fork.glamsterdam ≤ next.val.fork := by
          obtain ⟨fork, state⟩ := z
          cases fork <;> dsimp only at fulu <;>
            first
              | exact absurd fulu (by decide)
              | (simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
                  throwThe, MonadExceptOf.throw, reduceCtorEq] at nextOk
                 first
                   | done
                   | (obtain ⟨_, -, rfl⟩ := nextOk; exact Nat.le_refl _)
                   | (obtain ⟨_, -, rfl⟩ := nextOk
                      exact Nat.le_of_lt (by decide : Fork.glamsterdam < Fork.hegota))
                   | (obtain ⟨_, -, rfl⟩ := nextOk
                      exact Nat.le_of_lt (by decide : Fork.glamsterdam < Fork.pq)))
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans reached later) early) (Nat.lt_irrefl _)
      · cases ok
        exact Nat.le_refl _
    exact processUpgrades_eq_of_fork_le ok stays
end EthLib.Consensus
