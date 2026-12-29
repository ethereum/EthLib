module

public import EthLib.Consensus.Proofs.Transition.Totality.RunFromAltair
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds

/-!
# Proofs: a run from Electra before Gloas meets its hypotheses

A run of slots from Electra or Fulu that ends before Gloas meets the four hypotheses of a run.

It needs a compounding validator at the cap whose balance stays above the cap.

The queue of pending deposits must be empty, so that no key enters the registry.

The queue of pending consolidations must be empty, so that none moves the balance of the validator.
-/

@[expose] public section

namespace EthLib.Consensus

open Base EpochStage EpochTrace

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A validator at the cap from an epoch stays so from any later epoch. -/
private theorem AtCapElectra.mono {epoch later : Epoch} {validator : Validator}
    (atCap : AtCapElectra preset epoch validator) (le : epoch.toNat ≤ later.toNat) :
    AtCapElectra preset later validator :=
  ⟨atCap.unslashed, atCap.queued,
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp atCap.active) le),
    atCap.staying, atCap.compounding, atCap.capped⟩

/-- A validator at the cap from an epoch is active at any later epoch below the far future one. -/
private theorem AtCapElectra.isActive {epoch later : Epoch} {validator : Validator}
    (atCap : AtCapElectra preset epoch validator) (le : epoch.toNat ≤ later.toNat)
    (small : later.toNat < 2 ^ 64 - 1) :
    isActiveValidator validator later = true := by
  have active := UInt64.le_iff_toNat_le.mp atCap.active
  simp only [isActiveValidator, atCap.staying, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  exact ⟨by omega, small⟩

/-- Before the Gloas fork epoch, no upgrade from Fulu is due. -/
private theorem not_upgradeDue_fulu {state : BeaconState preset .fusaka}
    (early : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat)
    (due : upgradeDue config ⟨.fusaka, state⟩ = true) : False := by
  simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
    beq_iff_eq] at due
  have epoch : (computeEpochAtSlot preset state.slot).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  rw [due.2] at epoch
  omega

/-- From Electra before Gloas, an upgrade due before the Gloas fork epoch carries the state. -/
private theorem upgradeNext_beforeGloas
    -- The state `pre` is the state before the upgrade.
    {pre : ForkedBeaconState preset}
    -- The state `post` is the state after the upgrade, at a later fork.
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The fork of `pre` is from Electra.
    (electra : .pectra ≤ pre.fork)
    -- The fork of `pre` is before Gloas.
    (beforeGloas : pre.fork < .glamsterdam)
    -- The epoch of the slot is before the Gloas fork epoch.
    (early : pre.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat)
    -- The upgrade is due at the slot.
    (due : upgradeDue config pre = true)
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeNext config checks pre = .ok post) :
    -- The fork of `post` is from Electra and before Gloas.
    ∃ electra' : .pectra ≤ post.val.fork, post.val.fork < .glamsterdam ∧
      -- The slot, the registry and the balances stay.
      post.val.state.slot = pre.state.slot ∧
      post.val.state.validators.data = pre.state.validators.data ∧
      post.val.state.balances.data = pre.state.balances.data ∧
      -- The inactivity scores stay.
      (post.val.state.inactivityScores (Nat.le_trans (by decide) electra')).data =
        (pre.state.inactivityScores (Nat.le_trans (by decide) electra)).data ∧
      -- The queues of pending deposits and consolidations stay.
      (post.val.state.pendingDeposits electra').data = (pre.state.pendingDeposits electra).data ∧
      (post.val.state.pendingConsolidations electra').data =
        (pre.state.pendingConsolidations electra).data := by
  obtain ⟨fork, state⟩ := pre
  dsimp only at electra beforeGloas early due computed
  cases fork
  case pectra =>
    -- The upgrade to Fulu copies these fields.
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨fuluState, fuluOk, rfl⟩ := computed
    unfold upgradeToFulu at fuluOk
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at fuluOk
    obtain ⟨_, _, rfl⟩ := fuluOk
    exact ⟨by dsimp only; decide, by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case fusaka =>
    -- The upgrade to Gloas is due only at its fork epoch, which the run does not reach.
    exact (not_upgradeDue_fulu early due).elim
  all_goals first
    | exact absurd electra (by decide)
    | exact absurd beforeGloas (by decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- From Electra before Gloas, the upgrades due before the Gloas fork epoch carry the state. -/
private theorem processUpgrades_beforeGloas
    -- The state before the upgrades and the state after them.
    {forked after : ForkedBeaconState preset}
    -- The fork of `forked` is from Electra.
    (electra : .pectra ≤ forked.fork)
    -- The fork of `forked` is before Gloas.
    (beforeGloas : forked.fork < .glamsterdam)
    -- The epoch of the slot is before the Gloas fork epoch.
    (early : forked.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat <
      config.GLOAS_FORK_EPOCH.toNat)
    -- The upgrades due at the slot take `forked` to `after`.
    (computed : processUpgrades config checks forked = .ok after) :
    -- The fork of `after` is from Electra and before Gloas.
    ∃ electra' : .pectra ≤ after.fork, after.fork < .glamsterdam ∧
      -- The slot, the registry and the balances stay.
      after.state.slot = forked.state.slot ∧
      after.state.validators.data = forked.state.validators.data ∧
      after.state.balances.data = forked.state.balances.data ∧
      -- The inactivity scores stay.
      (after.state.inactivityScores (Nat.le_trans (by decide) electra')).data =
        (forked.state.inactivityScores (Nat.le_trans (by decide) electra)).data ∧
      -- The queues of pending deposits and consolidations stay.
      (after.state.pendingDeposits electra').data = (forked.state.pendingDeposits electra).data ∧
      (after.state.pendingConsolidations electra').data =
        (forked.state.pendingConsolidations electra).data :=
  processUpgrades_induction_due (property := fun reached =>
      ∃ electra' : .pectra ≤ reached.fork, reached.fork < .glamsterdam ∧
        reached.state.slot = forked.state.slot ∧
        reached.state.validators.data = forked.state.validators.data ∧
        reached.state.balances.data = forked.state.balances.data ∧
        (reached.state.inactivityScores (Nat.le_trans (by decide) electra')).data =
          (forked.state.inactivityScores (Nat.le_trans (by decide) electra)).data ∧
        (reached.state.pendingDeposits electra').data =
          (forked.state.pendingDeposits electra).data ∧
        (reached.state.pendingConsolidations electra').data =
          (forked.state.pendingConsolidations electra).data)
    (fun due ⟨stepElectra, stepBefore, slot, validators, balances, scores, deposits,
        consolidations⟩ stepOk => by
      obtain ⟨nextElectra, nextBefore, nextSlot, nextValidators, nextBalances, nextScores,
        nextDeposits, nextConsolidations⟩ :=
        upgradeNext_beforeGloas stepElectra stepBefore (by rw [slot]; exact early) due stepOk
      exact ⟨nextElectra, nextBefore, nextSlot.trans slot, nextValidators.trans validators,
        nextBalances.trans balances, nextScores.trans scores, nextDeposits.trans deposits,
        nextConsolidations.trans consolidations⟩)
    ⟨electra, beforeGloas, rfl, rfl, rfl, rfl, rfl, rfl⟩ computed

/-- From Electra before Gloas, each draw of an upgrade on the way meets a validator at the cap.

The upgrade to Fulu draws the proposers of the epochs up to the seed lookahead. -/
private theorem UpgradesPass.beforeGloas {forked reached : ForkedBeaconState preset}
    -- The upgrades due at the slot pass from `forked` through `reached`.
    (passes : UpgradesPass config checks forked reached)
    -- The fork of `forked` is from Electra.
    (electra : .pectra ≤ forked.fork)
    -- The fork of `forked` is before Gloas.
    (beforeGloas : forked.fork < .glamsterdam)
    -- The epoch of the slot is before the Gloas fork epoch.
    (early : forked.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat <
      config.GLOAS_FORK_EPOCH.toNat)
    -- The epoch of the slot plus the seed lookahead stays below the far future epoch.
    (room : forked.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat +
      preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 - 1)
    -- A position and its validator.
    {index : Nat} {validator : Validator}
    -- The position holds `validator`.
    (found : forked.state.validators.data[index]? = some validator)
    -- That validator is compounding and at the cap from the current epoch.
    (atCap : AtCapElectra preset (getCurrentEpoch forked.state) validator)
    -- An upgrade is due from `reached`.
    (due : upgradeDue config reached = true) :
    -- The draws of that upgrade stop at a validator at the cap.
    UpgradeDraws reached := by
  induction passes with
  | refl forked =>
    obtain ⟨fork, state⟩ := forked
    dsimp only at electra beforeGloas early room found atCap due
    cases fork
    case pectra =>
      -- The validator at the cap is active in each of those epochs.
      intro offset within
      have epochNow := getCurrentEpoch_toNat state
      have later : (getCurrentEpoch state + offset.toUInt64).toNat =
          (getCurrentEpoch state).toNat + offset := by
        have offsetNat : offset.toUInt64.toNat = offset := by
          simp [Nat.toUInt64]
          omega
        rw [UInt64.toNat_add, offsetNat, Nat.mod_eq_of_lt]
        omega
      refine ⟨validator, Array.mem_of_getElem? found,
        atCap.isActive (by omega) (by omega), ?_⟩
      rw [atCap.capped]
      simp only [drawCap, show Fork.pectra ≤ Fork.pectra from by decide, ↓reduceIte]
    case fusaka => exact (not_upgradeDue_fulu early due).elim
    all_goals first
      | exact absurd electra (by decide)
      | exact absurd beforeGloas (by decide)
      | exact True.intro
  | step stepDue computed _ rest =>
    obtain ⟨nextElectra, nextBefore, nextSlot, nextValidators, -⟩ :=
      upgradeNext_beforeGloas electra beforeGloas early stepDue computed
    have sameEpoch : getCurrentEpoch _ = getCurrentEpoch _ := congrArg (computeEpochAtSlot preset)
      nextSlot
    exact rest nextElectra nextBefore (by rw [nextSlot]; exact early) (by rw [nextSlot]; exact room)
      (by rw [nextValidators]; exact found) (by rw [getCurrentEpoch, nextSlot]; exact atCap) due

/-- The facts that a run from Electra keeps, for one compounding validator at the cap.

The epochs count from an origin, and the drain and the scores grow with them. -/
private structure TrackedElectra (config : Config) (origin index : Nat) (validator : Validator)
    (balance : Gwei) (scoreStart : Nat) (reached : ForkedBeaconState preset) : Prop where
  /-- The fork is at least Electra. -/
  electra : .pectra ≤ reached.fork
  /-- The fork is before Gloas. -/
  beforeGloas : reached.fork < .glamsterdam
  /-- No validator has signed. -/
  quiet : Quiet reached.state
  /-- Every key passes validation. -/
  keys : KeysValid reached.state
  /-- The queue of pending deposits is empty. -/
  noDeposits : (reached.state.pendingDeposits electra).data = #[]
  /-- The queue of pending consolidations is empty. -/
  noConsolidations : (reached.state.pendingConsolidations electra).data = #[]
  /-- The validator keeps its record. -/
  found : reached.state.validators.data[index]? = some validator
  /-- The validator is at the cap from the current epoch. -/
  atCap : AtCapElectra preset (getCurrentEpoch reached.state) validator
  /-- The current epoch is at least the origin. -/
  later : origin ≤ (getCurrentEpoch reached.state).toNat
  /-- The balance lost at most the drain of the epochs since the origin. -/
  held : ∃ left, reached.state.balances.data[index]? = some left ∧
    balance.toNat ≤ left.toNat + preset.capDrain config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
      scoreStart ((getCurrentEpoch reached.state).toNat - origin)
  /-- Every score rose by at most the bias in each epoch since the origin. -/
  scored : ∀ score ∈ (reached.state.inactivityScores (Nat.le_trans (by decide) electra)).data,
    score.toNat ≤ scoreStart + config.INACTIVITY_SCORE_BIAS.toNat *
      ((getCurrentEpoch reached.state).toNat - origin)

/-- One slot keeps the tracked facts, within a run funded up to a last slot. -/
private theorem TrackedElectra.of_advanceSlot
    -- A state of a fork and the state one slot later.
    {fork : Fork} {state advanced : BeaconState preset fork}
    -- The origin, the tracked validator and its balance, a score bound and the last slot.
    {origin index : Nat} {validator : Validator} {balance : Gwei} {scoreStart limit : Nat}
    -- The caps before and from Electra and the activation balance are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The cap from Electra is above the ejection balance.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The inactivity penalty quotients of Altair and Bellatrix are positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The balance is at least the cap plus the drain of the epochs up to that of the last slot.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      preset.capDrain config preset.MAX_EFFECTIVE_BALANCE_ELECTRA scoreStart
        (limit / preset.SLOTS_PER_EPOCH.toNat - origin) ≤ balance.toNat)
    -- The next slot is at most the last slot.
    (within : state.slot.toNat + 1 ≤ limit)
    -- The state keeps the tracked facts.
    (holds : TrackedElectra config origin index validator balance scoreStart ⟨fork, state⟩)
    -- The slot takes `state` to `advanced`.
    (computed : advanceSlot config checks state = .ok advanced) :
    -- The state one slot later keeps the tracked facts.
    TrackedElectra config origin index validator balance scoreStart ⟨fork, advanced⟩ := by
  have quiet := holds.quiet.of_advanceSlot computed
  have epochNow := getCurrentEpoch_toNat state
  have epochNext := getCurrentEpoch_toNat advanced
  rw [advanceSlot_slot computed] at epochNext
  obtain ⟨electra, beforeGloas, -, keys, noDeposits, noConsolidations, found, atCap, later, held,
    scored⟩ := holds
  dsimp only at electra beforeGloas keys noDeposits noConsolidations found atCap later held scored
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  have validators : advanced.validators = run.epoched.validators := by rw [advancedEq]
  have balances : advanced.balances = run.epoched.balances := by rw [advancedEq]
  have deposits : advanced.pendingDeposits = run.epoched.pendingDeposits := by rw [advancedEq]
  have consolidations : advanced.pendingConsolidations = run.epoched.pendingConsolidations := by
    rw [advancedEq]
  have scores : ∀ altair, (advanced.inactivityScores altair).data =
      (run.epoched.inactivityScores altair).data := by
    subst advancedEq
    exact fun _ => rfl
  obtain ⟨last, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases epochedOk
  · -- The slot ends its epoch, so the epoch transition runs and the epoch moves on by one.
    have lastNat : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      have := congrArg UInt64.toNat last
      simpa [UInt64.toNat_mod, run.next_toNat] using this
    have succ := Nat.succ_div_of_mod_eq_zero lastNat
    have bounded := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) within
    obtain ⟨left, leftHeld, leftBound⟩ := held
    have fundedStep := Preset.capPenalty_le_of_funded (preset := preset) (config := config)
      (total := limit / preset.SLOTS_PER_EPOCH.toNat - origin) (by omega) funded leftBound
    obtain ⟨keysKept, depositsAfter, consolidationsAfter, foundAfter, after, afterHeld, lost⟩ :=
      processEpoch_atCapElectra electra beforeGloas aligned ejection quotients epochedOk
        noDeposits noConsolidations found atCap leftHeld scored fundedStep
    have moved : (getCurrentEpoch advanced).toNat - origin =
        (getCurrentEpoch state).toNat - origin + 1 := by
      omega
    refine ⟨electra, beforeGloas, quiet, ?_, ?_, ?_, ?_, atCap.mono (by dsimp only; omega),
      by dsimp only; omega, ⟨after, ?_, ?_⟩, ?_⟩ <;> dsimp only
    · rw [KeysValid, validators]
      exact KeysValid.of_keys keysKept keys
    · rw [deposits]
      exact depositsAfter
    · rw [consolidations]
      exact consolidationsAfter
    · rw [validators]
      exact foundAfter
    · rw [balances]
      exact afterHeld
    · rw [moved]
      simp only [Preset.capDrain, Nat.mul_succ, ← Nat.add_assoc]
      omega
    · intro score member
      rw [moved, Nat.mul_succ, ← Nat.add_assoc]
      have bound := processEpoch_scoreBound altair (by exact scored) epochedOk
      rw [scores altair] at member
      exact bound score member
  · -- The slot stays inside its epoch, so the state keeps its epoch.
    rw [same] at validators balances deposits consolidations scores
    have kept := nextSlot_epoch_of_inside run.next_toNat inside
    rw [run.next_toNat] at kept
    have same : getCurrentEpoch advanced = getCurrentEpoch state :=
      UInt64.toNat_inj.mp (epochNext.trans (kept.trans epochNow.symm))
    refine ⟨electra, beforeGloas, quiet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
      try rw [same]
    · rw [KeysValid, validators]
      exact keys
    · rw [deposits]
      exact noDeposits
    · rw [consolidations]
      exact noConsolidations
    · rw [validators]
      exact found
    · exact atCap
    · exact later
    · rw [balances]
      exact held
    · intro score member
      rw [scores] at member
      exact scored score member

/-- One slot across fork boundaries keeps the tracked facts, before the Gloas fork epoch. -/
private theorem TrackedElectra.of_advanceSlotAcross
    -- A state and the state one slot later, with the upgrades on the way.
    {reached next : ForkedBeaconState preset}
    -- The origin, the tracked validator and its balance, a score bound and the last slot.
    {origin index : Nat} {validator : Validator} {balance : Gwei} {scoreStart limit : Nat}
    -- The caps before and from Electra and the activation balance are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The cap from Electra is above the ejection balance.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The inactivity penalty quotients of Altair and Bellatrix are positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The balance is at least the cap plus the drain of the epochs up to that of the last slot.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      preset.capDrain config preset.MAX_EFFECTIVE_BALANCE_ELECTRA scoreStart
        (limit / preset.SLOTS_PER_EPOCH.toNat - origin) ≤ balance.toNat)
    -- The epoch of the last slot is before the Gloas fork epoch.
    (gloas : limit / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat)
    -- The next slot is at most the last slot.
    (within : reached.state.slot.toNat + 1 ≤ limit)
    -- The state keeps the tracked facts.
    (holds : TrackedElectra config origin index validator balance scoreStart reached)
    -- The slot and its upgrades take `reached` to `next`.
    (computed : advanceSlotAcross config checks reached = .ok next) :
    -- The next state keeps the tracked facts.
    TrackedElectra config origin index validator balance scoreStart next ∧
      -- Its slot is one more.
      next.state.slot.toNat = reached.state.slot.toNat + 1 := by
  obtain ⟨fork, state⟩ := reached
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have slot := advanceSlot_slot advancedOk
  obtain ⟨electra, beforeGloas, quiet, keys, noDeposits, noConsolidations, found, atCap, later,
    held, scored⟩ := TrackedElectra.of_advanceSlot aligned ejection quotients funded within holds
      advancedOk
  dsimp only at electra beforeGloas quiet keys noDeposits noConsolidations found atCap later held
  dsimp only at scored within slot
  -- The upgrades on the way stay before Gloas, and carry the state.
  obtain ⟨electra', beforeGloas', slotEq, validators, balances, scores, deposits,
    consolidations⟩ := processUpgrades_beforeGloas electra beforeGloas
      (Nat.lt_of_le_of_lt (Nat.div_le_div_right (by dsimp only; omega)) gloas) upgraded
  dsimp only at slotEq validators balances scores deposits consolidations
  have same : getCurrentEpoch next.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [slotEq]
  refine ⟨⟨electra', beforeGloas', Quiet.of_processUpgrades (forked := ⟨fork, advanced⟩) quiet
    upgraded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro member contained
    rw [validators] at contained
    exact keys member contained
  · rw [deposits]
    exact noDeposits
  · rw [consolidations]
    exact noConsolidations
  · rw [validators]
    exact found
  · rw [same]
    exact atCap
  · rw [same]
    exact later
  · rw [balances, same]
    exact held
  · intro score member
    rw [scores] at member
    rw [same]
    exact scored score member
  · rw [slotEq]
    exact slot

/-- A run of slots keeps the tracked facts, before the Gloas fork epoch. -/
private theorem TrackedElectra.of_advanceSlotsAcross {origin index : Nat} {validator : Validator}
    {balance : Gwei} {scoreStart limit : Nat}
    -- The caps before and from Electra and the activation balance are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The cap from Electra is above the ejection balance.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The inactivity penalty quotients of Altair and Bellatrix are positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The balance is at least the cap plus the drain of the epochs up to that of the last slot.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      preset.capDrain config preset.MAX_EFFECTIVE_BALANCE_ELECTRA scoreStart
        (limit / preset.SLOTS_PER_EPOCH.toNat - origin) ≤ balance.toNat)
    -- The epoch of the last slot is before the Gloas fork epoch.
    (gloas : limit / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat) :
    -- For every count of slots and states `start` and `reached`, the facts below hold.
    ∀ (steps : Nat) {start reached : ForkedBeaconState preset},
      -- Assume the state `start` keeps the tracked facts.
      TrackedElectra config origin index validator balance scoreStart start →
      -- Assume the slot of `start` plus the count is at most the last slot.
      start.state.slot.toNat + steps ≤ limit →
      -- Assume the run of that many slots takes `start` to `reached`.
      advanceSlotsAcross config checks steps start = .ok reached →
      -- The state `reached` then keeps the tracked facts.
      TrackedElectra config origin index validator balance scoreStart reached ∧
        -- The slot of `reached` is the slot of `start` plus the count.
        reached.state.slot.toNat = start.state.slot.toNat + steps
  | 0, start, reached, holds, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨holds, rfl⟩
  | steps + 1, start, reached, holds, within, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨nextHolds, nextSlot⟩ := TrackedElectra.of_advanceSlotAcross aligned ejection
      quotients funded gloas (by omega) holds nextOk
    obtain ⟨reachedHolds, reachedSlot⟩ := TrackedElectra.of_advanceSlotsAcross aligned ejection
      quotients funded gloas steps nextHolds (by omega) rest
    exact ⟨reachedHolds, by omega⟩

/-- A run from Electra or Fulu that ends before Gloas meets its four hypotheses. -/
theorem runHypotheses_of_quiet_electra
    -- The state the run starts from, and its count of slots.
    {forked : ForkedBeaconState preset} {count : Nat}
    -- The fork of the state is from Electra.
    (electra : .pectra ≤ forked.fork)
    -- The fork of the state is before Gloas.
    (beforeGloas : forked.fork < .glamsterdam)
    -- The caps before and from Electra and the activation balance are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The cap from Electra is above the ejection balance.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The inactivity penalty quotients of Altair and Bellatrix are positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The state is quiet: no validator has signed in the previous or the current epoch.
    (quiet : Quiet forked.state)
    -- Every key of its registry passes validation.
    (keys : ∀ validator ∈ forked.state.validators.data,
      ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point)
    -- The queue of pending deposits is empty, so no deposit adds a key that may be invalid.
    (noDeposits : (forked.state.pendingDeposits electra).data = #[])
    -- The queue of pending consolidations is empty, so none moves the balance of the validator.
    (noConsolidations : (forked.state.pendingConsolidations electra).data = #[])
    -- A position, its validator and its balance, and a bound on the scores.
    {index : Nat} {validator : Validator} {balance : Gwei} {scoreStart : Nat}
    -- The position reads `validator` in the registry.
    (found : forked.state.validators.data[index]? = some validator)
    -- That validator is compounding and at the cap from the current epoch.
    (atCap : AtCapElectra preset (getCurrentEpoch forked.state) validator)
    -- Its balance is `balance`.
    (held : forked.state.balances.data[index]? = some balance)
    -- Every inactivity score is at most a bound.
    (scored : ∀ score ∈ (forked.state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ scoreStart)
    -- The last slot of the run is in an epoch before the Gloas fork epoch.
    (beforeGloasEpoch : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat <
      config.GLOAS_FORK_EPOCH.toNat)
    -- The last epoch of the run plus the seed lookahead stays below the far future epoch.
    (lookahead : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat +
      preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 - 1)
    -- Its balance is at least the cap plus the drain of the epochs that the run crosses.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      preset.capDrain config preset.MAX_EFFECTIVE_BALANCE_ELECTRA scoreStart
        ((forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat -
          (getCurrentEpoch forked.state).toNat) ≤ balance.toNat) :
    -- In the first two epochs, the signers hold at most the active balance.
    SignersEarly config checks forked count ∧
      -- The draws of the run stop at a validator at the cap.
      DrawsAtCap config checks forked count ∧
      -- The states the run reaches are sized.
      StatesSized config checks forked count ∧
      -- Before Altair, the run ends within the epoch limit.
      EpochLimitBeforeAltair forked count := by
  -- The tracked facts hold at the start, with no epoch passed.
  have start : TrackedElectra config (getCurrentEpoch forked.state).toNat index validator balance
      scoreStart forked :=
    ⟨electra, beforeGloas, quiet, keys, noDeposits, noConsolidations, found, atCap, Nat.le_refl _,
      ⟨balance, held, by rw [Nat.sub_self]; exact Nat.le_add_right _ _⟩,
      by rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact scored⟩
  -- Every state the run reaches keeps the tracked facts, and its slot counts the steps.
  have tracked : ∀ steps < count, ∀ reached,
      advanceSlotsAcross config checks steps forked = .ok reached →
      TrackedElectra config (getCurrentEpoch forked.state).toNat index validator balance
        scoreStart reached ∧ reached.state.slot.toNat = forked.state.slot.toNat + steps :=
    fun steps short _ computed => TrackedElectra.of_advanceSlotsAcross aligned ejection quotients
      funded beforeGloasEpoch steps start (by omega) computed
  -- The bound for runs before Altair holds, since the run starts from Electra.
  refine ⟨?_, ?_, ?_, fun early =>
    absurd (Nat.lt_of_le_of_lt (Nat.le_trans (by decide : Fork.altair ≤ .pectra) electra) early)
      (by decide)⟩
  · intro steps short reached computed _ _ cached cachedOk
    obtain ⟨holds, -⟩ := tracked steps short reached computed
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    -- The state stays quiet, so the signers hold at most the total active balance.
    exact holds.quiet.signers
  · intro steps short reached computed
    obtain ⟨holds, slot⟩ := tracked steps short reached computed
    refine ⟨fun last cached cachedOk => ?_, fun advanced advancedOk upgrading passes due => ?_⟩
    · -- The caching of the slot keeps the registry, the balances, the queues and the scores.
      obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
      have validators : cached.validators = reached.state.validators := by rw [cachedEq]
      have balances : cached.balances = reached.state.balances := by rw [cachedEq]
      have deposits : cached.pendingDeposits = reached.state.pendingDeposits := by rw [cachedEq]
      have consolidations : cached.pendingConsolidations = reached.state.pendingConsolidations := by
        rw [cachedEq]
      have scores : ∀ altair, (cached.inactivityScores altair).data =
          (reached.state.inactivityScores altair).data := by
        subst cachedEq
        exact fun _ => rfl
      have epoch : getCurrentEpoch cached = getCurrentEpoch reached.state := by
        rw [cachedEq]
        rfl
      -- The slot ends its epoch, and the next epoch is within the run.
      have succ := Nat.succ_div_of_mod_eq_zero last
      have bounded := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
        (show reached.state.slot.toNat + 1 ≤ forked.state.slot.toNat + count by omega)
      have epochNow := getCurrentEpoch_toNat reached.state
      have later := holds.later
      obtain ⟨left, leftHeld, leftBound⟩ := holds.held
      have fundedStep := Preset.capPenalty_le_of_funded (preset := preset) (config := config)
        (total := (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat -
          (getCurrentEpoch forked.state).toNat) (by omega) funded leftBound
      -- A validator at the cap with a large balance keeps its record while the leak drains it.
      --
      -- So it meets every draw of the epoch, as long as its balance stays above the cap.
      have atReady : ∀ ready, run (action config checks) readyStages cached = .ok ready →
          validatorKeys ready = validatorKeys cached ∧
            ready.validators.data[index]? = some validator := fun ready readyOk => by
        obtain ⟨keysKept, -, -, readyFound, -⟩ := run_readyStages_atCapElectra holds.electra
          holds.beforeGloas aligned ejection quotients readyOk
          (by rw [deposits]; exact holds.noDeposits)
          (by rw [consolidations]; exact holds.noConsolidations)
          (by rw [validators]; exact holds.found) (by rw [epoch]; exact holds.atCap)
          (by rw [balances]; exact leftHeld)
          (fun score member => holds.scored score (by rw [← scores]; exact member)) fundedStep
        exact ⟨keysKept, readyFound⟩
      -- From Electra, the cap of the draws is the cap of compounding credentials.
      have capped : validator.effectiveBalance.toNat = drawCap preset reached.fork := by
        rw [holds.atCap.capped]
        simp only [drawCap, holds.electra, ↓reduceIte]
      refine ⟨fun _ _ readyState readyOk => ?_, fun _ _ readyState readyOk => ?_,
        fun _ synced syncedOk => ?_,
        fun gloas => absurd (Nat.lt_of_le_of_lt gloas holds.beforeGloas) (by decide)⟩
      -- From Electra, the keys change only by the deposits, and the queue is empty.
      · refine KeysValid.of_keys (atReady readyState readyOk).1 ?_
        intro member contained
        rw [validators] at contained
        exact holds.keys member contained
      -- The validator is active in the next epoch, at the cap.
      · have next : (getCurrentEpoch cached + 1).toNat =
            (getCurrentEpoch reached.state).toNat + 1 := by
          rw [epoch, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
          omega
        exact ⟨validator, Array.mem_of_getElem? (atReady readyState readyOk).2,
          holds.atCap.isActive (by omega) (by omega), capped⟩
      -- From Fulu, the validator is active one epoch past the seed lookahead, at the cap.
      · rw [EpochTrace.run, List.foldlM_append, bind_ok_iff] at syncedOk
        obtain ⟨readyState, readyOk, syncOk⟩ := syncedOk
        simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure,
          Except.ok.injEq] at syncOk
        obtain ⟨syncedState, syncEdge, rfl⟩ := syncOk
        -- The update of the sync committees keeps the registry.
        have edge := action_cases.mp syncEdge
        have altair : .altair ≤ reached.fork := Nat.le_trans (by decide) holds.electra
        simp only [Edge, altair, ↓reduceDIte] at edge
        have kept : syncedState.validators = readyState.validators := by
          rw [processSyncCommitteeUpdates_frame edge]
        have next : (getCurrentEpoch cached + preset.MIN_SEED_LOOKAHEAD + 1).toNat =
            (getCurrentEpoch reached.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
          rw [epoch, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_one,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact ⟨validator,
          Array.mem_of_getElem? (by rw [kept]; exact (atReady readyState readyOk).2),
          holds.atCap.isActive (by omega) (by omega), fun _ => holds.atCap.unslashed, capped⟩
    · -- Each draw of the upgrades on the way meets the validator at the cap.
      have advancedHolds := TrackedElectra.of_advanceSlot aligned ejection quotients funded
        (by omega) holds advancedOk
      have advancedSlot := advanceSlot_slot advancedOk
      have epochBound := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
        (show advanced.slot.toNat ≤ forked.state.slot.toNat + count by omega)
      exact passes.beforeGloas advancedHolds.electra advancedHolds.beforeGloas
        (Nat.lt_of_le_of_lt epochBound beforeGloasEpoch) (by dsimp only; omega)
        advancedHolds.found advancedHolds.atCap due
  · intro steps short reached computed gloas
    obtain ⟨holds, -⟩ := tracked steps short reached computed
    exact absurd (Nat.lt_of_le_of_lt gloas holds.beforeGloas) (by decide)

end EthLib.Consensus
