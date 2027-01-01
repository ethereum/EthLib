module

public import EthLib.Consensus.BeaconApi.Duties
public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.HonestPtcSeat
import EthLib.Consensus.Proofs.LivenessRecentVotes
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# `Consensus.Proofs.BeaconApi.PtcDutiesReachable`

PTC duties fetched ahead along chain steps persist on every branch before PQ.

Across PQ, a validator keeps its slot when seated below `PTC_SIZE_PQ`.

Otherwise it moves to a later slot or none, with its leanXMSS key.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.BeaconApi

open EthLib EthLib.Base EthLib.Consensus EthLib.Base.Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}


/-! ## Slots and dependent roots along a chain -/

/-- A step of a chain does not lower the slot. -/
private theorem chainStep_slot_le {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) :
    x.state.slot.toNat ≤ y.state.slot.toNat := by
  cases step with
  | slot computed =>
    have moved := (advanceSlotAcross_cases computed).1
    omega
  | block engine signed validated ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    show _ ≤ run.processed.slot.toNat
    rw [(frame_processBlock run.processedOk).slot]

/-- Steps of a chain do not lower the slot. -/
private theorem chainSteps_slot_le {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y) :
    x.state.slot.toNat ≤ y.state.slot.toNat := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step held => exact Nat.le_trans held (chainStep_slot_le step)

/-- Steps of a chain leave the registry no smaller. -/
private theorem chainSteps_validators_size_le {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y) :
    x.state.validators.data.size ≤ y.state.validators.data.size := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step held => exact Nat.le_trans held step.validators_size_le

/-- A dependent root with lag 0 or 1 persists along chain steps while held in the ring. -/
theorem dependentRoot_of_chainSteps {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    -- The dependent-root lag is 0 or 1.
    {lag : Nat} (small : lag ≤ 1) {epoch : Epoch} {genesisRoot root : Root}
    -- `x` computes the dependent root.
    (computed : BeaconApi.dependentRoot x.state lag epoch genesisRoot = .ok root)
    -- `y` still holds that root in its block-root ring.
    (kept : (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat = 0 ∨
      y.state.slot.toNat < (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    -- `y` computes the same dependent root.
    BeaconApi.dependentRoot y.state lag epoch genesisRoot = .ok root := by
  unfold BeaconApi.dependentRoot at computed ⊢
  by_cases under : epoch.toNat < lag
  · simp only [under, ↓reduceIte] at computed ⊢
    exact computed
  simp only [under, ↓reduceIte] at computed ⊢
  obtain ⟨start, startOk, rest⟩ := bind_ok_iff.mp computed
  refine bind_ok_iff.mpr ⟨start, startOk, ?_⟩
  by_cases zero : start = 0
  · simp only [zero, ↓reduceIte] at rest ⊢
    exact rest
  simp only [zero, ↓reduceIte] at rest ⊢
  rw [mapError_ok_iff] at rest startOk ⊢
  -- The first slot of the epoch minus the lag, as a number.
  have sub : (epoch - lag.toUInt64).toNat = epoch.toNat - lag := by
    rcases (show lag = 0 ∨ lag = 1 by omega) with rfl | rfl
    · simp
    · have one : (1 : Nat).toUInt64 = 1 := rfl
      rw [one, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp
  have startNat : start.toNat = (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [(mulChecked_ok_iff.mp startOk).2, sub]
  have startPos : 0 < start.toNat := by
    rcases Nat.eq_zero_or_pos start.toNat with eq | pos
    · exact absurd (UInt64.toNat_inj.mp (by simpa using eq)) zero
    · exact pos
  have prev : (start - 1).toNat = start.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  obtain ⟨below, roomFits, within, -⟩ := getBlockRootAtSlot_ok_iff.mp rest
  have slotLe := chainSteps_slot_le steps
  obtain ⟨other, otherOk⟩ := getBlockRootAtSlot_exists (state := y.state) (slot := start - 1)
    (by omega) roomFits (by rcases kept with k | k <;> omega) (by omega)
  have back := blockRoot_of_chainSteps steps (UInt64.lt_iff_toNat_lt.mpr below) otherOk
  rw [rest] at back
  rw [otherOk, ← back]

/-! ## The PTC assignment along a chain -/

/-- The assignment is the search over the slots of the epoch, for an epoch in the lookahead. -/
private theorem getPtcAssignment_eq_find {fork : Fork} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex} {slots : List Slot}
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (lookahead : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (listed : epochSlots preset epoch = .ok slots) :
    getPtcAssignment config state gloas epoch index =
      findPtcSlot config state gloas index slots := by
  have within : epoch ≤ getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD := by
    rw [UInt64.le_iff_toNat_le, toNat_add_of_lt fits]
    exact lookahead
  simp [getPtcAssignment, addChecked_of_lt fits, within, listed, Except.mapError, bind,
    Except.bind]

/-- An assignment that succeeds is in the lookahead and is the search over the slots of its epoch.
-/
private theorem getPtcAssignment_ok_cases {fork : Fork} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex} {found : Option Slot}
    (assigned : getPtcAssignment config state gloas epoch index = .ok found) :
    (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat ∧
      ∃ slots, epochSlots preset epoch = .ok slots ∧
        findPtcSlot config state gloas index slots = .ok found := by
  have fits := getPtcAssignment_fits assigned
  have lookahead : epoch.toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
    refine Nat.le_of_not_lt fun late => ?_
    rw [getPtcAssignment_too_far late] at assigned
    cases assigned
  refine ⟨fits, lookahead, ?_⟩
  have within : epoch ≤ getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD := by
    rw [UInt64.le_iff_toNat_le, toNat_add_of_lt fits]
    exact lookahead
  cases listed : epochSlots preset epoch with
  | error fault =>
    simp [getPtcAssignment, addChecked_of_lt fits, within, listed, Except.mapError, bind,
      Except.bind] at assigned
  | ok slots =>
    exact ⟨slots, rfl, by rwa [getPtcAssignment_eq_find fits lookahead listed] at assigned⟩

/-- A search over committees that all have a value gives a value. -/
private theorem findPtcSlot_exists {fork : Fork} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : ValidatorIndex} :
    ∀ {slots : List Slot},
      (∀ slot ∈ slots, ∃ committee, getPtc config state gloas slot = .ok committee) →
      ∃ found, findPtcSlot config state gloas index slots = .ok found
  | [], _ => ⟨none, rfl⟩
  | first :: rest, read => by
    obtain ⟨committee, committeeOk⟩ := read first List.mem_cons_self
    rw [findPtcSlot]
    simp only [committeeOk, Except.mapError, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · exact findPtcSlot_exists fun slot mem => read slot (List.mem_cons_of_mem _ mem)

/-- One step of the search, once the committee of its first slot is known. -/
private theorem findPtcSlot_cons {fork : Fork} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : ValidatorIndex} {first : Slot} {rest : List Slot}
    {committee : PayloadTimelinessCommittee preset fork}
    (read : getPtc config state gloas first = .ok committee) :
    findPtcSlot config state gloas index (first :: rest) =
      if index ∈ committee.toList then .ok (some first)
      else findPtcSlot config state gloas index rest := by
  rw [findPtcSlot]
  simp only [read, Except.mapError, bind, Except.bind]
  split <;> rfl

/-- Two states whose committees have the same members at each slot find the same slot. -/
private theorem findPtcSlot_congr {forkX forkY : Fork} {stateX : BeaconState preset forkX}
    {stateY : BeaconState preset forkY} {gloasX : .glamsterdam ≤ forkX}
    {gloasY : .glamsterdam ≤ forkY} {index : ValidatorIndex} :
    ∀ {slots : List Slot},
      (∀ slot ∈ slots, ∃ cx cy, getPtc config stateX gloasX slot = .ok cx ∧
        getPtc config stateY gloasY slot = .ok cy ∧ cy.toList = cx.toList) →
      findPtcSlot config stateY gloasY index slots = findPtcSlot config stateX gloasX index slots
  | [], _ => rfl
  | first :: rest, same => by
    obtain ⟨cx, cy, cxOk, cyOk, eq⟩ := same first List.mem_cons_self
    rw [findPtcSlot_cons cxOk, findPtcSlot_cons cyOk, eq,
      findPtcSlot_congr fun slot mem => same slot (List.mem_cons_of_mem _ mem)]

/-- A member of a cut committee: some position below the cut holds it. -/
private theorem mem_take_iff {α : Type} {l : List α} {n : Nat} {v : α} :
    v ∈ l.take n ↔ ∃ i < n, l[i]? = some v := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_take] at hi
    by_cases lt : i < n
    · rw [ite_eq_left lt] at hi
      exact ⟨i, lt, hi⟩
    · rw [ite_eq_right lt] at hi
      cases hi
  · rintro ⟨i, lt, hi⟩
    exact ⟨i, by rw [List.getElem?_take, ite_eq_left lt]; exact hi⟩

/-- The search where each committee is cut to its first `n` members.

The slot found before the cut stays when the cut keeps the validator there.

Otherwise the search finds a later slot or none. -/
private theorem findPtcSlot_cut {forkX forkY : Fork} {stateX : BeaconState preset forkX}
    -- The later state and fork proofs.
    {stateY : BeaconState preset forkY} {gloasX : .glamsterdam ≤ forkX}
    -- The validator index and prefix cut length.
    {gloasY : .glamsterdam ≤ forkY} {index : ValidatorIndex} {n : Nat} :
    -- The candidate slots are strictly increasing.
    ∀ {slots : List Slot}, slots.Pairwise (· < ·) →
      -- Each committee in `stateY` is the length-`n` prefix of the committee in `stateX`.
      (∀ slot ∈ slots, ∃ cx cy, getPtc config stateX gloasX slot = .ok cx ∧
        getPtc config stateY gloasY slot = .ok cy ∧ cy.toList = cx.toList.take n) →
      -- No slot in `stateX` implies no slot in `stateY`.
      (findPtcSlot config stateX gloasX index slots = .ok none →
        findPtcSlot config stateY gloasY index slots = .ok none) ∧
      -- A slot found in `stateX` stays if seated in the prefix, else moves later or to none.
      ∀ slot, findPtcSlot config stateX gloasX index slots = .ok (some slot) →
        ∃ cx, getPtc config stateX gloasX slot = .ok cx ∧
          (index ∈ cx.toList.take n →
            findPtcSlot config stateY gloasY index slots = .ok (some slot)) ∧
          (index ∉ cx.toList.take n →
            findPtcSlot config stateY gloasY index slots = .ok none ∨
              ∃ later, slot < later ∧ later ∈ slots ∧
                findPtcSlot config stateY gloasY index slots = .ok (some later))
  | [], _, _ => ⟨fun _ => rfl, fun slot found => by
      simp [findPtcSlot, pure, Except.pure] at found⟩
  | first :: rest, sorted, cut => by
    rw [List.pairwise_cons] at sorted
    obtain ⟨cx, cy, cxOk, cyOk, eq⟩ := cut first List.mem_cons_self
    have restCut : ∀ slot ∈ rest, ∃ cx cy, getPtc config stateX gloasX slot = .ok cx ∧
        getPtc config stateY gloasY slot = .ok cy ∧ cy.toList = cx.toList.take n :=
      fun slot mem => cut slot (List.mem_cons_of_mem _ mem)
    obtain ⟨noneRest, someRest⟩ := findPtcSlot_cut sorted.2 restCut
    rw [findPtcSlot_cons cxOk, findPtcSlot_cons cyOk, eq]
    by_cases member : index ∈ cx.toList
    · rw [ite_eq_left member]
      refine ⟨(fun found => by cases found), fun slot found => ?_⟩
      cases found
      refine ⟨cx, cxOk, (fun kept => by rw [ite_eq_left kept]), fun lost => ?_⟩
      rw [ite_eq_right lost]
      obtain ⟨result, resultOk⟩ := findPtcSlot_exists (config := config) (state := stateY)
        (gloas := gloasY) (index := index) (slots := rest) fun slot mem => by
          obtain ⟨_, c, _, cOk, _⟩ := restCut slot mem
          exact ⟨c, cOk⟩
      cases result with
      | none => exact .inl resultOk
      | some later =>
        have mem := (findPtcSlot_sound resultOk).1
        exact .inr ⟨later, sorted.1 later mem, List.mem_cons_of_mem _ mem, resultOk⟩
    · have notKept : index ∉ cx.toList.take n := fun mem => member (List.mem_of_mem_take mem)
      rw [ite_eq_right member, ite_eq_right notKept]
      refine ⟨noneRest, fun slot found => ?_⟩
      obtain ⟨c, cOk, kept, lost⟩ := someRest slot found
      refine ⟨c, cOk, kept, fun gone => ?_⟩
      rcases lost gone with none | ⟨later, lt, mem, ok⟩
      · exact .inl none
      · exact .inr ⟨later, lt, List.mem_cons_of_mem _ mem, ok⟩

/-- Along chain steps, `getPtcAssignment` reduces to a sorted slot search with prefix cuts. -/
private theorem assignment_frame {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    -- `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) {gloasY : .glamsterdam ≤ y.fork} {epoch : Epoch}
    -- `y` has not passed `epoch` by more than one epoch.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1)
    -- The lookahead epoch fits in 64 bits.
    (fits : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The lookahead slot window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {index : ValidatorIndex} {found : Option Slot}
    -- `x` computes the PTC assignment.
    (assigned : getPtcAssignment config x.state gloas epoch index = .ok found) :
    -- Some sorted slot list in `epoch` drives both searches with prefix-cut committees.
    ∃ slots, slots.Pairwise (· < ·) ∧ (∀ s ∈ slots, computeEpochAtSlot preset s = epoch) ∧
      findPtcSlot config x.state gloas index slots = .ok found ∧
      getPtcAssignment config y.state gloasY epoch index =
        findPtcSlot config y.state gloasY index slots ∧
      ∀ s ∈ slots, ∃ cx cy, getPtc config x.state gloas s = .ok cx ∧
        getPtc config y.state gloasY s = .ok cy ∧
        cy.toList = cx.toList.take (ptcSize preset y.fork).toNat := by
  obtain ⟨-, lookahead, slots, listed, search⟩ := getPtcAssignment_ok_cases assigned
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps steps)
  have assignedY := getPtcAssignment_eq_find (config := config) (gloas := gloasY)
    (index := index) fits (by omega) listed
  have inEpoch : ∀ slot ∈ slots, computeEpochAtSlot preset slot = epoch :=
    fun slot mem => mem_epochSlots listed mem
  refine ⟨slots, epochSlots_pairwise listed, inEpoch, search, assignedY, ?_⟩
  cases slots with
  | nil => exact fun slot mem => absurd mem (List.not_mem_nil)
  | cons first rest =>
    -- The search read the committee of the first slot, so the epoch is from the Gloas fork epoch.
    rw [findPtcSlot] at search
    obtain ⟨committee, committeeOk, -⟩ := bind_ok_iff.mp search
    rw [mapError_ok_iff] at committeeOk
    obtain ⟨position, positionOk, -⟩ := getPtc_ok committeeOk
    have forkLe := (ptcWindowPosition_sound positionOk).1
    rw [inEpoch first List.mem_cons_self] at forkLe
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
      rw [← epochSlots_length listed]
      exact Nat.succ_pos _
    intro slot mem
    have slotEpoch := inEpoch slot mem
    obtain ⟨cy, cyOk⟩ := getPtc_exists (config := config) (state := y.state) gloasY
      (slot := slot) positive fits windowFits (by rw [slotEpoch]; exact forkLe)
      (by rw [slotEpoch]; exact recent) (by rw [slotEpoch]; omega)
    obtain ⟨cx, cxOk, taken⟩ := getPtc_take_of_chainSteps steps gloas
      (by rw [slotEpoch]; exact lookahead) fits windowFits cyOk
    exact ⟨cx, cy, cxOk, cyOk, taken⟩

/-- A requested validator of a state is the validator at its index. -/
private theorem getValidator_of_requested {fork : Fork} {state : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (found : BeaconApi.requestedValidator state index = .ok validator) :
    state.validators.data[index.toNat]? = some validator := by
  unfold BeaconApi.requestedValidator at found
  rw [mapError_ok_iff] at found
  unfold getValidator at found
  cases listed : state.validators.data[index.toNat]? with
  | none => rw [listed] at found; cases found
  | some entry =>
    rw [listed] at found
    cases found
    rfl

/-- The validator at an index is the requested validator. -/
private theorem requested_of_getElem? {fork : Fork} {state : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (listed : state.validators.data[index.toNat]? = some validator) :
    BeaconApi.requestedValidator state index = .ok validator ∧
      getValidator state index = .ok validator := by
  have read : getValidator state index = .ok validator := by
    unfold getValidator
    rw [listed]
  refine ⟨?_, read⟩
  unfold BeaconApi.requestedValidator
  rw [read]
  rfl

/-! ## The PTC duty of a validator along a chain -/

/-- The parts of a PTC duty that succeeds: the requested validator and the assignment. -/
private theorem ptcDuty_ok_cases {fork : Fork} {state : BeaconState preset fork}
    -- The fork, epoch, validator index, and computed duty.
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex}
    -- The returned duty option.
    {duty : Option BeaconApi.PtcDuty}
    -- `ptcDuty` succeeds with `duty`.
    (computed : BeaconApi.ptcDuty config state gloas epoch index = .ok duty) :
    -- The validator lookup and PTC assignment both succeed and assemble `duty`.
    ∃ validator found, BeaconApi.requestedValidator state index = .ok validator ∧
      getPtcAssignment config state gloas epoch index = .ok found ∧
      duty = found.map fun slot =>
        { pubkey := BeaconApi.dutyPubkey fork validator, validatorIndex := index, slot } := by
  unfold BeaconApi.ptcDuty at computed
  obtain ⟨validator, validatorOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨found, foundOk, rest⟩ := bind_ok_iff.mp rest
  rw [mapError_ok_iff] at foundOk
  refine ⟨validator, found, validatorOk, foundOk, ?_⟩
  cases found with
  | none => cases rest; rfl
  | some slot => cases rest; rfl

/-- A PTC duty from the requested validator and the assignment. -/
private theorem ptcDuty_of_parts {fork : Fork} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex} {validator : Validator}
    {found : Option Slot}
    (validatorOk : BeaconApi.requestedValidator state index = .ok validator)
    (foundOk : getPtcAssignment config state gloas epoch index = .ok found) :
    BeaconApi.ptcDuty config state gloas epoch index = .ok (found.map fun slot =>
      { pubkey := BeaconApi.dutyPubkey fork validator, validatorIndex := index, slot }) := by
  unfold BeaconApi.ptcDuty
  rw [validatorOk]
  simp only [bind, Except.bind, foundOk, Except.mapError]
  cases found <;> rfl

/-- Before PQ: a PTC duty that a state gives, a later state on the chain gives too. -/
theorem ptcDuty_of_chainSteps_early {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    -- `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) {gloasY : .glamsterdam ≤ y.fork}
    -- `y` has not reached PQ.
    (early : y.fork < .pq) {epoch : Epoch}
    -- `y` has not passed `epoch` by more than one epoch.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1)
    -- The lookahead epoch fits in 64 bits.
    (fits : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The lookahead slot window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {index : ValidatorIndex} {duty : Option BeaconApi.PtcDuty}
    -- `x` computes the PTC duty.
    (computed : BeaconApi.ptcDuty config x.state gloas epoch index = .ok duty) :
    -- `y` computes the same PTC duty.
    BeaconApi.ptcDuty config y.state gloasY epoch index = .ok duty := by
  obtain ⟨validator, found, validatorOk, foundOk, rfl⟩ := ptcDuty_ok_cases computed
  obtain ⟨slots, -, -, search, assignedY, cut⟩ :=
    assignment_frame steps gloas (gloasY := gloasY) recent fits windowFits foundOk
  have earlyX : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps steps) early
  -- Before PQ the cut keeps every member, so both searches agree.
  have same : ∀ slot ∈ slots, ∃ cx cy, getPtc config x.state gloas slot = .ok cx ∧
      getPtc config y.state gloasY slot = .ok cy ∧ cy.toList = cx.toList := by
    intro slot mem
    obtain ⟨cx, cy, cxOk, cyOk, taken⟩ := cut slot mem
    refine ⟨cx, cy, cxOk, cyOk, ?_⟩
    rw [taken, List.take_of_length_le]
    rw [Vector.length_toList, ptcSize_of_lt_pq early, ptcSize_of_lt_pq earlyX]
  have foundY : getPtcAssignment config y.state gloasY epoch index = .ok found := by
    rw [assignedY, findPtcSlot_congr same, search]
  -- The validator keeps its key along the chain.
  obtain ⟨keys, -⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps steps (PqUncrossed.of_lt_pq early)
  obtain ⟨current, listed, sameKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix keys (getValidator_of_requested validatorOk)
  rw [ptcDuty_of_parts (requested_of_getElem? listed).1 foundY]
  have pubkey : BeaconApi.dutyPubkey y.fork current = BeaconApi.dutyPubkey x.fork validator := by
    unfold BeaconApi.dutyPubkey
    have notY : ¬.pq ≤ y.fork := Nat.not_le_of_lt early
    have notX : ¬.pq ≤ x.fork := Nat.not_le_of_lt earlyX
    rw [ite_eq_right notY, ite_eq_right notX, sameKey]
  rw [pubkey]

/-- `List.mapM` agrees when `g` matches `f` on every succeeding element. -/
private theorem mapM_ok_of {α β ε : Type} {f g : α → Except ε β}
    (agree : ∀ a b, f a = .ok b → g a = .ok b) :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → l.mapM g = .ok r
  | [], r, mapped => by simpa using mapped
  | a :: l, r, mapped => by
    rw [List.mapM_cons] at mapped ⊢
    obtain ⟨b, bOk, rest⟩ := bind_ok_iff.mp mapped
    obtain ⟨bs, bsOk, rest⟩ := bind_ok_iff.mp rest
    rw [agree a b bOk, mapM_ok_of agree bsOk]
    exact rest

/-- Before PQ: the PTC duties that a state gives, a later state on the chain gives too. -/
theorem ptcDuties_of_chainSteps_early {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    -- `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) {gloasY : .glamsterdam ≤ y.fork}
    -- `y` has not reached PQ.
    (early : y.fork < .pq)
    -- The historical-vector window covers the seed lookahead.
    (mixes : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {epoch : Epoch}
    -- `y` has not passed `epoch` by more than one epoch.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1)
    -- The lookahead epoch fits in 64 bits.
    (fits : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The lookahead slot window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {indices : List ValidatorIndex} {duties : List BeaconApi.PtcDuty}
    -- `x` computes the PTC duties list.
    (computed : BeaconApi.ptcDuties config x.state gloas epoch indices = .ok duties) :
    -- `y` computes the same PTC duties list.
    BeaconApi.ptcDuties config y.state gloasY epoch indices = .ok duties := by
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps steps)
  rw [BeaconApi.ptcDuties_eq] at computed ⊢
  by_cases empty : indices = []
  · rw [ite_eq_left empty] at computed
    cases computed
  rw [ite_eq_right empty] at computed ⊢
  by_cases window : (getCurrentEpoch x.state).toNat ≤ epoch.toNat + 1 ∧
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 1 ∧
      config.GLOAS_FORK_EPOCH.toNat ≤ epoch.toNat ∧
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  · rw [ite_eq_left window] at computed
    rw [ite_eq_left ⟨recent, (by omega), window.2.2.1, (by omega)⟩]
    by_cases distinct : indices.Nodup
    · rw [ite_eq_left distinct] at computed ⊢
      obtain ⟨mapped, mappedOk, rfl⟩ := map_ok_iff.mp computed
      rw [mapM_ok_of (fun index duty ok => ptcDuty_of_chainSteps_early steps gloas
        (gloasY := gloasY) early recent fits windowFits ok) mappedOk]
      rfl
    · rw [ite_eq_right distinct] at computed
      cases computed
  · rw [ite_eq_right window] at computed
    cases computed

/-- From PQ, PTC duties keep their slot when seated below `PTC_SIZE_PQ` or move later. -/
theorem ptcDuty_of_chainSteps_pq {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    -- `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) {gloasY : .glamsterdam ≤ y.fork}
    -- `y` is at PQ or later.
    (pq : .pq ≤ y.fork) {epoch : Epoch}
    -- `y` has not passed `epoch` by more than one epoch.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1)
    -- The lookahead epoch fits in 64 bits.
    (fits : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The lookahead slot window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- A validator with no PTC duty at `x` has none at `y`.
    (∀ index, BeaconApi.ptcDuty config x.state gloas epoch index = .ok none →
      BeaconApi.ptcDuty config y.state gloasY epoch index = .ok none) ∧
    -- A validator with a duty at `x` keeps its slot if seated below `PTC_SIZE_PQ`, else moves.
    ∀ index duty, BeaconApi.ptcDuty config x.state gloas epoch index = .ok (some duty) →
      ∃ validator committee, getValidator y.state index = .ok validator ∧
        getPtc config x.state gloas duty.slot = .ok committee ∧
        ((∃ i < preset.PTC_SIZE_PQ.toNat, committee.toList[i]? = some index) →
          BeaconApi.ptcDuty config y.state gloasY epoch index =
            .ok (some { pubkey := .xmss validator.xmssPubkey, validatorIndex := index,
                        slot := duty.slot })) ∧
        ((¬∃ i < preset.PTC_SIZE_PQ.toNat, committee.toList[i]? = some index) →
          BeaconApi.ptcDuty config y.state gloasY epoch index = .ok none ∨
            ∃ later, duty.slot < later ∧ computeEpochAtSlot preset later = epoch ∧
              BeaconApi.ptcDuty config y.state gloasY epoch index =
                .ok (some { pubkey := .xmss validator.xmssPubkey, validatorIndex := index,
                            slot := later })) := by
  have size : (ptcSize preset y.fork).toNat = preset.PTC_SIZE_PQ.toNat := by
    unfold ptcSize
    rw [ite_eq_left pq]
  have key : ∀ validator : Validator,
      BeaconApi.dutyPubkey y.fork validator = .xmss validator.xmssPubkey := fun validator => by
    unfold BeaconApi.dutyPubkey
    rw [ite_eq_left pq]
  -- The registry only grows, so the requested validator is still there.
  have registered : ∀ {index : ValidatorIndex} {validator : Validator},
      BeaconApi.requestedValidator x.state index = .ok validator →
      ∃ current, BeaconApi.requestedValidator y.state index = .ok current ∧
        getValidator y.state index = .ok current := by
    intro index validator validatorOk
    have listed := getValidator_of_requested validatorOk
    obtain ⟨inside, -⟩ := Array.getElem?_eq_some_iff.mp listed
    have insideY : index.toNat < y.state.validators.data.size :=
      Nat.lt_of_lt_of_le inside (chainSteps_validators_size_le steps)
    exact ⟨_, requested_of_getElem? (Array.getElem?_eq_getElem insideY)⟩
  constructor
  · intro index computed
    obtain ⟨validator, found, validatorOk, foundOk, same⟩ := ptcDuty_ok_cases computed
    cases found with
    | some slot => cases same
    | none =>
      obtain ⟨slots, sorted, -, search, assignedY, cut⟩ :=
        assignment_frame steps gloas (gloasY := gloasY) recent fits windowFits foundOk
      obtain ⟨current, currentOk, -⟩ := registered validatorOk
      have foundY : getPtcAssignment config y.state gloasY epoch index = .ok none := by
        rw [assignedY]
        exact (findPtcSlot_cut sorted cut).1 search
      rw [ptcDuty_of_parts currentOk foundY]
      rfl
  · intro index duty computed
    obtain ⟨validator, found, validatorOk, foundOk, same⟩ := ptcDuty_ok_cases computed
    cases found with
    | none => cases same
    | some slot =>
      cases same
      obtain ⟨slots, sorted, inEpoch, search, assignedY, cut⟩ :=
        assignment_frame steps gloas (gloasY := gloasY) recent fits windowFits foundOk
      obtain ⟨current, currentOk, currentRead⟩ := registered validatorOk
      obtain ⟨cx, cxOk, kept, lost⟩ := (findPtcSlot_cut sorted cut).2 slot search
      refine ⟨current, cx, currentRead, cxOk, fun seated => ?_, fun gone => ?_⟩
      · rw [size] at kept
        rw [ptcDuty_of_parts currentOk (assignedY.trans (kept (mem_take_iff.mpr seated))), key]
        rfl
      · rw [size] at lost
        rcases lost (fun mem => gone (mem_take_iff.mp mem)) with none | ⟨later, lt, mem, ok⟩
        · left
          rw [ptcDuty_of_parts currentOk (assignedY.trans none)]
          rfl
        · right
          refine ⟨later, lt, inEpoch later mem, ?_⟩
          rw [ptcDuty_of_parts currentOk (assignedY.trans ok), key]
          rfl


/-- Before PQ, a PTC duties response persists along chain steps while its root is held. -/
theorem dutiesResponse_ptc_of_chainSteps_early {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    -- `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork)
    -- `y` is at Gloas or later.
    {gloasY : .glamsterdam ≤ y.fork}
    -- `y` has not reached PQ.
    (early : y.fork < .pq)
    -- The historical-vector window covers the seed lookahead.
    (mixes : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {epoch : Epoch}
    -- `y` has not passed `epoch` by more than one epoch.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1)
    -- The lookahead epoch fits in 64 bits.
    (fits : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The lookahead slot window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {indices : List ValidatorIndex} {genesisRoot : Root} {response}
    -- `x` serves the PTC duties response.
    (computed :
      BeaconApi.dutiesResponse config x.state .ptc epoch indices genesisRoot = .ok response)
    -- `y` still holds the dependent root in its block-root ring.
    (kept :
      (epoch.toNat - if epoch = config.GLOAS_FORK_EPOCH then 0 else 1) *
            preset.SLOTS_PER_EPOCH.toNat = 0 ∨
        y.state.slot.toNat <
          (epoch.toNat - if epoch = config.GLOAS_FORK_EPOCH then 0 else 1) *
              preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    -- `y` serves the exact same PTC duties response.
    BeaconApi.dutiesResponse config y.state .ptc epoch indices genesisRoot = .ok response := by
  have small : (if epoch = config.GLOAS_FORK_EPOCH then 0 else 1) ≤ 1 := by
    split <;> omega
  unfold BeaconApi.dutiesResponse at computed ⊢
  simp only [gloas, gloasY, ↓reduceDIte] at computed ⊢
  obtain ⟨duties, dutiesOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨root, rootOk, rest⟩ := bind_ok_iff.mp rest
  rw [ptcDuties_of_chainSteps_early steps gloas early mixes recent fits windowFits dutiesOk]
  simp only [bind, Except.bind]
  rw [dependentRoot_of_chainSteps steps small rootOk kept]
  exact rest

end EthLib.Consensus.Proofs.BeaconApi
