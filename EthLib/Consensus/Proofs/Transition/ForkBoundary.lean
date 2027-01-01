module

public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.Upgrade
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

/-- From Heze, no upgrade succeeds, since EthLib models no consensus fork after Heze. -/
theorem upgradeNext_ne_ok_of_heze_le {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (heze : .heze ≤ pre.fork) : upgradeNext config checks pre ≠ .ok post := by
  intro computed
  have next := upgradeNext_fork computed
  obtain ⟨fork, state⟩ := pre
  dsimp only at heze next
  cases fork <;> first | exact absurd heze (by decide) | simp [Config.nextConsensusFork] at next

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

/-- Slots up to the first slot of the next fork run in the old fork, then the upgrades apply. -/
theorem processSlotsAcross_to_forkStart {fork next : Fork} {epoch : Epoch}
    {state : BeaconState preset fork} {after : ForkedBeaconState preset} {start : Slot}
    -- The fork schedule puts the next fork at this epoch.
    (scheduled : config.nextConsensusFork fork = some (next, epoch))
    -- The target is the first slot of that epoch.
    (started : computeStartSlotAtEpoch preset epoch = .ok start)
    -- The run reaches the target across the fork boundary.
    (run : processSlotsAcross config checks { fork := fork, state := state } start = .ok after) :
    -- The slots run in the old fork up to the target.
    ∃ pre, processSlots config checks state start = .ok pre ∧
      -- The upgrades due at the target then give the result.
      processUpgrades config checks { fork := fork, state := pre } = .ok after := by
  obtain ⟨later, steps⟩ := processSlotsAcross_ok_iff.mp run
  have lt : state.slot.toNat < start.toNat := UInt64.lt_iff_toNat_lt.mp later
  generalize countEq : start.toNat - state.slot.toNat = count at *
  suffices ∃ pre, advanceSlots config checks count state = .ok pre ∧
      processUpgrades config checks { fork := fork, state := pre } = .ok after by
    obtain ⟨pre, slots, upgraded⟩ := this
    exact ⟨pre, processSlots_ok_iff.mpr ⟨later, by rwa [countEq]⟩, upgraded⟩
  clear run later
  induction count generalizing state with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      -- The final step runs the old slot first and then upgrades its result.
      obtain ⟨reached, last, rest⟩ := bind_ok_iff.mp steps
      cases show reached = _ from Except.ok.inj rest
      obtain ⟨pre, advanced, upgraded⟩ := bind_ok_iff.mp last
      exact ⟨pre, bind_ok_iff.mpr ⟨pre, advanced, rfl⟩, upgraded⟩
    | succ n =>
      -- Earlier steps cannot reach the scheduled upgrade.
      rw [advanceSlotsAcross, advanceSlotAcross_of_before (fun scheduledFork due => by
        rw [scheduled, Option.mem_def, Option.some.injEq] at due
        subst scheduledFork
        rw [← (computeStartSlotAtEpoch_ok_iff.mp started).2]
        omega)] at steps
      obtain ⟨reached, advanced, rest⟩ := bind_ok_iff.mp steps
      obtain ⟨stepped, one, rfl⟩ := map_ok_iff.mp advanced
      have moved := advanceSlot_slot one
      obtain ⟨pre, slots, upgraded⟩ := ih (state := stepped) (by omega) (by omega) rest
      exact ⟨pre, bind_ok_iff.mpr ⟨stepped, one, slots⟩, upgraded⟩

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
    refine upgradeFrame_carryFields state _ ?_
    dsimp only
    decide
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

/-- From Gloas, the upgrades due at a slot keep what the upgrade to Heze keeps.

A reading of the state that the upgrade to Heze leaves unchanged has the same value after them. -/
theorem processUpgrades_read_of_glamsterdam_le {α : Type}
    -- A reading of a state of any fork.
    (read : (fork : Base.Fork) → BeaconState preset fork → α)
    -- The upgrade to Heze keeps the reading.
    (heze : ∀ pre : BeaconState preset .glamsterdam, read _ (upgradeHezeFields config pre) =
      read _ pre)
    {forked after : ForkedBeaconState preset}
    -- The upgrades due at its slot take it to `after`.
    (computed : processUpgrades config checks forked = .ok after)
    -- The state is at Gloas or later.
    (gloas : .glamsterdam ≤ forked.fork) :
    -- The reading is the same after the upgrades.
    read _ after.state = read _ forked.state := by
  refine (processUpgrades_induction
    (property := fun reached => .glamsterdam ≤ reached.fork ∧
      read _ reached.state = read _ forked.state)
    (fun {pre post} ⟨later, same⟩ ok => ?_) ⟨gloas, rfl⟩ computed).2
  obtain ⟨fork, state⟩ := pre
  cases fork <;> dsimp only at later <;> try exact absurd later (by decide)
  -- From Gloas the only upgrade is to Heze; Heze has none.
  · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨show Fork.glamsterdam ≤ .heze by decide, (heze state).trans same⟩
  · simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at ok

/-- An upgrade keeps a property of the states from Gloas that the upgrade to Gloas establishes.

The upgrade to Heze must keep it. -/
private theorem upgradeNext_fromGloas
    -- A property of the states from Gloas.
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    -- The upgrade to Gloas establishes it.
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    -- The upgrade to Heze keeps it.
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .heze},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    -- The state `pre` is of any fork.
    {pre : ForkedBeaconState preset}
    -- The state `post` is of a later fork than `pre`.
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The property holds at `pre` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ pre.fork, property _ pre.state gloas)
    -- The next upgrade takes `pre` to `post`.
    (computed : Consensus.upgradeNext config checks pre = .ok post) :
    -- The property holds at `post` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ post.val.fork, property _ post.val.state gloas := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- Only the upgrade to Gloas reaches Gloas from an earlier fork; the upgrade to Heze keeps it.
  all_goals first
    | (subst computed; intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | (intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
        | exact fun _ => toGloas upgraded
        | exact fun _ => toHeze (holds (Nat.le_refl _)) upgraded)

/-- The upgrades due at a slot keep a property of the states from Gloas. -/
theorem processUpgrades_fromGloas
    -- A property of the states from Gloas.
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    -- The upgrade to Gloas establishes it.
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    -- The upgrade to Heze keeps it.
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .heze},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    {forked after : ForkedBeaconState preset}
    -- The property holds at `forked` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ forked.fork, property _ forked.state gloas)
    -- The upgrades due at the slot of `forked` take it to `after`.
    (computed : Consensus.processUpgrades config checks forked = .ok after) :
    -- The property holds at `after` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ after.fork, property _ after.state gloas :=
  processUpgrades_induction
    (property := fun upgraded => ∀ gloas : .glamsterdam ≤ upgraded.fork,
      property _ upgraded.state gloas)
    (fun held stepOk => upgradeNext_fromGloas toGloas toHeze held stepOk) holds computed

/-- The upgrades due at a slot keep the slot. -/
theorem processUpgrades_slot {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    after.state.slot = forked.state.slot :=
  processUpgrades_induction (property := fun state => state.state.slot = forked.state.slot)
    (fun same stepOk => (upgradeFrame_upgradeNext stepOk).slot.trans same) rfl computed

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

/-- One more slot after a run of slots is a run of one slot more. -/
theorem advanceSlotsAcross_snoc :
    ∀ {count : Nat} {forked reached next : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok reached →
        advanceSlotAcross config checks reached = .ok next →
          advanceSlotsAcross config checks (count + 1) forked = .ok next
  | 0, forked, reached, next, computed, last => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp only [advanceSlotsAcross]
    exact bind_ok_iff.mpr ⟨next, last, rfl⟩
  | count + 1, forked, reached, next, computed, last => by
    rw [advanceSlotsAcross] at computed
    obtain ⟨first, firstOk, rest⟩ := bind_ok_iff.mp computed
    rw [advanceSlotsAcross]
    exact bind_ok_iff.mpr ⟨first, firstOk, advanceSlotsAcross_snoc rest last⟩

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
                      exact Nat.le_of_lt (by decide : Fork.glamsterdam < Fork.heze)))
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans reached later) early) (Nat.lt_irrefl _)
      · cases ok
        exact Nat.le_refl _
    exact processUpgrades_eq_of_fork_le ok stays
end EthLib.Consensus
