module

public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.LivenessRecentVotes
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.RootLinks

/-!
# Proofs: PTC duties fetched ahead along a chain

Before PQ, a PTC duty for an epoch persists along a chain, up to one epoch past it.

From PQ, a validator keeps its slot if it is among the first `PTC_SIZE_PQ` members of its committee.

Otherwise it loses its duty or gets a later slot of the epoch.

A duty it keeps carries its leanXMSS key.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.BeaconApi

open EthLib EthLib.Base EthLib.Consensus EthLib.Base.Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Dependent roots along a chain -/

/-- A dependent root persists along chain steps while held in the block-root ring. -/
theorem dependentRoot_of_chainSteps {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    {lag : Nat} {epoch : Epoch} {genesisRoot root : Root}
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
  -- The epoch minus the lag does not underflow.
  have sub : (epoch - lag.toUInt64).toNat = epoch.toNat - lag := by
    have lagNat : lag.toUInt64.toNat = lag := by
      have := epoch.toNat_lt
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), lagNat]
  have startNat : start.toNat = (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [(mulChecked_ok_iff.mp startOk).2, sub]
  have startPos : 0 < start.toNat := by
    rcases Nat.eq_zero_or_pos start.toNat with eq | pos
    · exact absurd (UInt64.toNat_inj.mp (by simpa using eq)) zero
    · exact pos
  have prev : (start - 1).toNat = start.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  obtain ⟨below, roomFits, within, -⟩ := getBlockRootAtSlot_ok_iff.mp rest
  have slotLe := slot_le_of_chainSteps steps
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

/-- A successful assignment is in the lookahead and is the search over the slots of its epoch. -/
private theorem getPtcAssignment_ok_cases {fork : Fork} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex} {found : Option Slot}
    (assigned : getPtcAssignment config state gloas epoch index = .ok found) :
    epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat ∧
      ∃ slots, epochSlots preset epoch = .ok slots ∧
        findPtcSlot config state gloas index slots = .ok found := by
  have fits := getPtcAssignment_fits assigned
  have lookahead : epoch.toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
    refine Nat.le_of_not_lt fun late => ?_
    rw [getPtcAssignment_too_far late] at assigned
    cases assigned
  refine ⟨lookahead, ?_⟩
  have within : epoch ≤ getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD := by
    rw [UInt64.le_iff_toNat_le, toNat_add_of_lt fits]
    exact lookahead
  cases listed : epochSlots preset epoch with
  | error fault =>
    simp [getPtcAssignment, addChecked_of_lt fits, within, listed, Except.mapError, bind,
      Except.bind] at assigned
  | ok slots =>
    exact ⟨slots, rfl, by rwa [getPtcAssignment_eq_find fits lookahead listed] at assigned⟩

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

/-- Cutting each committee to its first `n` members keeps a validator's slot, or moves it later. -/
private theorem findPtcSlot_cut {forkX forkY : Fork} {stateX : BeaconState preset forkX}
    -- The later state and the fork proof of the earlier one.
    {stateY : BeaconState preset forkY} {gloasX : .glamsterdam ≤ forkX}
    -- The fork proof of the later state, the validator and the cut length.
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
        (gloas := gloasY) (validatorIndex := index) (slots := rest) fun slot mem => by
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

/-- Along chain steps, both PTC assignments are one sorted slot search, with cut committees. -/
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
  obtain ⟨lookahead, slots, listed, search⟩ := getPtcAssignment_ok_cases assigned
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps steps)
  have assignedY := getPtcAssignment_eq_find (config := config) (gloas := gloasY)
    (index := index) fits (by omega) listed
  have inEpoch : ∀ slot ∈ slots, computeEpochAtSlot preset slot = epoch :=
    fun slot mem => mem_epochSlots listed mem
  refine ⟨slots, epochSlots_pairwise listed, inEpoch, search, assignedY, ?_⟩
  cases slots with
  | nil => exact fun slot mem => absurd mem (List.not_mem_nil)
  | cons first rest =>
    -- The search read the committee of the first slot, so the epoch is from the Gloas fork on.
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

/-! ## The PTC duty of a validator along a chain -/

/-- The parts of a PTC duty that succeeds: the requested validator and the assignment. -/
private theorem ptcDuty_ok_cases {fork : Fork} {state : BeaconState preset fork}
    -- The fork proof, the epoch and the validator index.
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex}
    -- The duty, if any.
    {duty : Option BeaconApi.PtcDuty}
    -- The PTC duty succeeds with `duty`.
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

/-- Before PQ: a PTC duty that a state gives, a later state at most an epoch past it gives too. -/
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
    validators_getElem?_of_validatorKeys_prefix keys
      (getValidator_eq_ok_iff.mp (mapError_ok_iff.mp validatorOk))
  rw [ptcDuty_of_parts (mapError_ok_iff.mpr (getValidator_eq_ok_iff.mpr listed)) foundY]
  have pubkey : BeaconApi.dutyPubkey y.fork current = BeaconApi.dutyPubkey x.fork validator := by
    unfold BeaconApi.dutyPubkey
    have notY : ¬.pq ≤ y.fork := Nat.not_le_of_lt early
    have notX : ¬.pq ≤ x.fork := Nat.not_le_of_lt earlyX
    rw [ite_eq_right notY, ite_eq_right notX, sameKey]
  rw [pubkey]

/-- Before PQ: the PTC duties a state gives, a later state at most an epoch past them gives too. -/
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
      rw [mapM_congr (g := BeaconApi.ptcDuty config x.state gloas epoch) fun index mem => ?_,
        mappedOk]
      · rfl
      obtain ⟨duty, dutyOk⟩ := mapM_ok_of_mem mappedOk index mem
      rw [ptcDuty_of_chainSteps_early steps gloas (gloasY := gloasY) early recent fits windowFits
        dutyOk, dutyOk]
    · rw [ite_eq_right distinct] at computed
      cases computed
  · rw [ite_eq_right window] at computed
    cases computed

/-- The registry only grows along chain steps, so a requested validator is still there. -/
private theorem requestedValidator_of_chainSteps {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y) {index : ValidatorIndex}
    {validator : Validator}
    (validatorOk : BeaconApi.requestedValidator x.state index = .ok validator) :
    ∃ current, BeaconApi.requestedValidator y.state index = .ok current ∧
      getValidator y.state index = .ok current := by
  obtain ⟨inside, -⟩ :=
    Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp (mapError_ok_iff.mp validatorOk))
  have insideY : index.toNat < y.state.validators.data.size :=
    Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps steps)
  have read := getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem insideY)
  exact ⟨_, mapError_ok_iff.mpr read, read⟩

/-- At every fork, a validator with no PTC duty keeps none along chain steps. -/
theorem ptcDuty_none_of_chainSteps {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    -- `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) {gloasY : .glamsterdam ≤ y.fork}
    {epoch : Epoch}
    -- `y` has not passed `epoch` by more than one epoch.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1)
    -- The lookahead epoch fits in 64 bits.
    (fits : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The lookahead slot window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {index : ValidatorIndex}
    -- `x` gives the validator no PTC duty.
    (computed : BeaconApi.ptcDuty config x.state gloas epoch index = .ok none) :
    -- `y` gives it none either.
    BeaconApi.ptcDuty config y.state gloasY epoch index = .ok none := by
  obtain ⟨validator, found, validatorOk, foundOk, same⟩ := ptcDuty_ok_cases computed
  cases found with
  | some slot => cases same
  | none =>
    obtain ⟨slots, sorted, -, search, assignedY, cut⟩ :=
      assignment_frame steps gloas (gloasY := gloasY) recent fits windowFits foundOk
    obtain ⟨current, currentOk, -⟩ := requestedValidator_of_chainSteps steps validatorOk
    rw [ptcDuty_of_parts currentOk (assignedY.trans ((findPtcSlot_cut sorted cut).1 search))]
    rfl

/-- Once at PQ, a PTC duty stays if among the first `PTC_SIZE_PQ` members, else moves or ends. -/
theorem ptcDuty_some_of_chainSteps_pq {x y : ForkedBeaconState preset}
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
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {index : ValidatorIndex} {duty : BeaconApi.PtcDuty}
    -- `x` gives the validator a PTC duty.
    (computed : BeaconApi.ptcDuty config x.state gloas epoch index = .ok (some duty)) :
    -- The validator at `y` and the committee of the duty slot at `x`.
    ∃ validator committee, getValidator y.state index = .ok validator ∧
      getPtc config x.state gloas duty.slot = .ok committee ∧
      -- Among the first `PTC_SIZE_PQ` members, the validator keeps its slot, with its leanXMSS key.
      (index ∈ committee.toList.take preset.PTC_SIZE_PQ.toNat →
        BeaconApi.ptcDuty config y.state gloasY epoch index =
          .ok (some { pubkey := .xmss validator.xmssPubkey, validatorIndex := index,
                      slot := duty.slot })) ∧
      -- Otherwise it has no duty, or a later slot of the same epoch.
      (index ∉ committee.toList.take preset.PTC_SIZE_PQ.toNat →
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
  obtain ⟨validator, found, validatorOk, foundOk, same⟩ := ptcDuty_ok_cases computed
  cases found with
  | none => cases same
  | some slot =>
    cases same
    obtain ⟨slots, sorted, inEpoch, search, assignedY, cut⟩ :=
      assignment_frame steps gloas (gloasY := gloasY) recent fits windowFits foundOk
    obtain ⟨current, currentOk, currentRead⟩ := requestedValidator_of_chainSteps steps validatorOk
    obtain ⟨cx, cxOk, kept, lost⟩ := (findPtcSlot_cut sorted cut).2 slot search
    refine ⟨current, cx, currentRead, cxOk, fun seated => ?_, fun gone => ?_⟩
    · rw [size] at kept
      rw [ptcDuty_of_parts currentOk (assignedY.trans (kept seated)), key]
      rfl
    · rw [size] at lost
      rcases lost gone with none | ⟨later, lt, mem, ok⟩
      · left
        rw [ptcDuty_of_parts currentOk (assignedY.trans none)]
        rfl
      · right
        refine ⟨later, lt, inEpoch later mem, ?_⟩
        rw [ptcDuty_of_parts currentOk (assignedY.trans ok), key]
        rfl

/-- Before PQ, a PTC duties response persists along chain steps, up to an epoch past it. -/
theorem dutiesResponse_ptc_of_chainSteps_early {x y : ForkedBeaconState preset}
    -- Chain steps reach `y` from `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    -- `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork)
    -- `y` has not reached PQ.
    (early : y.fork < .pq)
    -- The historical-vector window covers the seed lookahead.
    (mixes : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The block-root ring spans at least three epochs, so it still holds the dependent root.
    (ring : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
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
      BeaconApi.dutiesResponse config x.state .ptc epoch indices genesisRoot = .ok response) :
    -- `y` serves the same PTC duties response.
    BeaconApi.dutiesResponse config y.state .ptc epoch indices genesisRoot = .ok response := by
  -- For a lag of at most one, the block-root ring of `y` still holds the dependent-root slot.
  have kept : ∀ lag ≤ 1, (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat = 0 ∨
      y.state.slot.toNat < (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    intro lag small
    rw [getCurrentEpoch_toNat] at recent
    rcases Nat.eq_zero_or_pos (epoch.toNat - lag) with zero | pos
    · exact .inl (by rw [zero, Nat.zero_mul])
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with none | positive
    · exact .inl (by rw [none, Nat.mul_zero])
    refine .inr ?_
    have below : y.state.slot.toNat < (epoch.toNat + 1 + 1) * preset.SLOTS_PER_EPOCH.toNat :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_of_le recent) positive
    have shift : (epoch.toNat + 1 + 1) * preset.SLOTS_PER_EPOCH.toNat ≤
        (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat +
          3 * preset.SLOTS_PER_EPOCH.toNat := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have gloasY : .glamsterdam ≤ y.fork := Nat.le_trans gloas (fork_le_of_chainSteps steps)
  unfold BeaconApi.dutiesResponse at computed ⊢
  simp only [gloas, gloasY, ↓reduceDIte] at computed ⊢
  obtain ⟨duties, dutiesOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨root, rootOk, rest⟩ := bind_ok_iff.mp rest
  rw [ptcDuties_of_chainSteps_early steps gloas early mixes recent fits windowFits dutiesOk]
  simp only [bind, Except.bind]
  rw [dependentRoot_of_chainSteps steps rootOk (kept _ (by split <;> omega))]
  exact rest

end EthLib.Consensus.Proofs.BeaconApi
