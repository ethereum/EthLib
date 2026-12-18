module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Execution
import EthLib.Consensus.Proofs.Transition.Payload

/-!
# Proofs: the beacon state transition

The caching of a slot keeps the slot.

Each slot step moves it on by exactly one.

From Capella the execution part of a block runs its withdrawals.

Then the payload, or from Gloas the bid, writes its fields.

A valid block ran on the state at its slot.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork}

/-- Clearing the availability of the next payload changes only the availability bits.

Their bit at the slot after the state's slot, in the circular buffer, is then false. -/
theorem unsetNextPayloadAvailability_ok {gloas : .glamsterdam ≤ fork}
    (computed : unsetNextPayloadAvailability state gloas = .ok after) :
    ∃ (next : Slot) (bits : Vector Bool preset.SLOTS_PER_HISTORICAL_ROOT.toNat),
      next.toNat = state.slot.toNat + 1 ∧
      writeCircular (state.executionPayloadAvailability gloas).bits next false = .ok bits ∧
      after = { state with executionPayloadAvailability := fun _ => ⟨bits⟩ } := by
  simp only [unsetNextPayloadAvailability, bind_ok_iff, liftArith, mapError_ok_iff,
    addChecked_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨next, ⟨_, sum⟩, bits, written, rfl⟩ := computed
  exact ⟨next, bits, by simpa using sum, written, rfl⟩

/-- The fields that the caching of a slot writes. -/
structure SlotWrites (preset : Preset) (fork : Base.Fork) where
  /-- The state roots. -/
  stateRoots : RootedVector Root preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  /-- The block roots. -/
  blockRoots : RootedVector Root preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  /-- The latest block header. -/
  latestBlockHeader : BeaconBlockHeader
  /-- From Gloas, the payload availability bits. -/
  executionPayloadAvailability : Since .glamsterdam fork (ExecutionPayloadAvailability preset)

/-- The state with the fields that the caching of a slot writes taken from the writes. -/
abbrev SlotWrites.apply (w : SlotWrites preset fork) (state : BeaconState preset fork) :
    BeaconState preset fork :=
  { state with
    stateRoots := w.stateRoots
    blockRoots := w.blockRoots
    latestBlockHeader := w.latestBlockHeader
    executionPayloadAvailability := w.executionPayloadAvailability }

/-- The availability step of a slot changes only the availability bits. -/
theorem processNextPayloadAvailability_ok
    (computed : processNextPayloadAvailability state = .ok after) :
    ∃ availability : Since .glamsterdam fork (ExecutionPayloadAvailability preset),
      after = { state with executionPayloadAvailability := availability } := by
  unfold processNextPayloadAvailability at computed
  split at computed
  · obtain ⟨_, _, _, _, rfl⟩ := unsetNextPayloadAvailability_ok (liftAccessor_ok.mp computed)
    exact ⟨_, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨_, rfl⟩

/-- The caching of a slot changes only the state and block roots, the header and the payload bits.

The result is the state with those fields replaced. -/
theorem processSlot_ok (computed : processSlot state = .ok after) :
    ∃ w : SlotWrites preset fork, after = w.apply state := by
  unfold processSlot at computed
  simp only [bind_ok_iff, liftSsz_ok, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, computed⟩ := computed
  obtain ⟨availability, rfl⟩ := processNextPayloadAvailability_ok computed
  exact ⟨⟨_, _, _, availability⟩, rfl⟩

/-- The caching of a slot writes one block root, at the position of the slot.

That root is the root of the latest block header of the result. -/
theorem processSlot_blockRoots (computed : processSlot state = .ok after) :
    ∃ root, hashTreeRoot after.latestBlockHeader = .ok root ∧
      writeCircular state.blockRoots.elements state.slot root = .ok after.blockRoots.elements := by
  unfold processSlot at computed
  simp only [bind_ok_iff, liftSsz_ok, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, root, hashed, _, written, computed⟩ := computed
  have elements := writeCircularRooted_elements state.blockRoots state.slot root
  rw [written] at elements
  obtain ⟨_, rfl⟩ := processNextPayloadAvailability_ok computed
  exact ⟨root, hashed, elements.symm⟩

/-- The caching of a slot keeps the slot. -/
theorem processSlot_slot (computed : processSlot state = .ok after) : after.slot = state.slot := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  rfl

/-- From Gloas, after the caching of a slot, the payload of the next slot is not available.

Its bit is the one at the next slot modulo the length of the circular buffer. -/
theorem processSlot_nextPayloadUnavailable (gloas : .glamsterdam ≤ fork)
    (computed : processSlot state = .ok after) :
    (after.executionPayloadAvailability gloas).bits[(state.slot.toNat + 1) %
      preset.SLOTS_PER_HISTORICAL_ROOT.toNat]? = some false := by
  unfold processSlot at computed
  simp only [bind_ok_iff, liftSsz_ok, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, computed⟩ := computed
  unfold processNextPayloadAvailability at computed
  split at computed
  · obtain ⟨next, bits, sum, written, rfl⟩ :=
      unsetNextPayloadAvailability_ok (liftAccessor_ok.mp computed)
    simpa [UInt64.toNat_mod, sum] using getElem?_writeCircular written
  · contradiction

/-- The caching of a slot keeps the flags of both epochs. -/
theorem processSlot_participation (computed : processSlot state = .ok after) :
    after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact ⟨rfl, rfl⟩

/-- The values of one slot step, each with the step that gives it.

At the last slot of an epoch the epoch step runs the epoch transition.

At any other slot it keeps the state. -/
structure AdvanceSlotRun (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) where
  /-- The next slot. -/
  next : Slot
  /-- The addition of 1 to the slot of the state before the step succeeds, with no overflow. -/
  nextOk : addChecked state.slot 1 = .ok next
  /-- The state with the roots of the slot cached. -/
  cached : BeaconState preset fork
  /-- The caching of the slot succeeds from the state before the slot. -/
  cachedOk : processSlot state = .ok cached
  /-- The state after the epoch step. -/
  epoched : BeaconState preset fork
  /-- The epoch step at the next slot succeeds from the state with the slot cached. -/
  epochedOk : processEpochIfLastSlot config checks next cached = .ok epoched

/-- The state after one slot: the state after the epoch step, at the next slot. -/
abbrev AdvanceSlotRun.result (run : AdvanceSlotRun config checks state) :
    BeaconState preset fork :=
  { run.epoched with slot := run.next }

/-- The next slot of a slot step is the slot of the state plus one. -/
theorem AdvanceSlotRun.next_toNat (run : AdvanceSlotRun config checks state) :
    run.next.toNat = state.slot.toNat + 1 := by
  have sum := (addChecked_ok_iff.mp run.nextOk).2
  simpa only [UInt64.toNat_one] using sum

/-- The addition of 1 to the slot, with its errors lifted, gives the next slot. -/
theorem AdvanceSlotRun.liftedNextOk (run : AdvanceSlotRun config checks state) :
    liftAccessor (liftArith (addChecked state.slot 1)) = .ok run.next := by
  rw [run.nextOk]
  rfl

/-- A successful slot step gives a run whose result is the state it returns.

The step reads the next slot, caches the slot, then runs the epoch step. -/
theorem advanceSlot_steps (computed : advanceSlot config checks state = .ok after) :
    ∃ run : AdvanceSlotRun config checks state, after = run.result := by
  simp only [advanceSlot, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨next, nextOk, cached, cachedOk, epoched, epochedOk, rfl⟩ := computed
  exact ⟨⟨next, nextOk, cached, cachedOk, epoched, epochedOk⟩, rfl⟩

/-- Given a run, one slot step succeeds and returns its result. -/
theorem advanceSlot_eq_result (run : AdvanceSlotRun config checks state) :
    advanceSlot config checks state = .ok run.result := by
  simp only [advanceSlot, liftAccessor, liftArith, Except.mapError, run.nextOk, run.cachedOk,
    run.epochedOk, bind, Except.bind, pure, Except.pure]

/-- The epoch step of a slot runs the epoch transition when the next slot starts an epoch.

At any other slot it keeps the state. -/
theorem processEpochIfLastSlot_cases {next : Slot}
    (computed : processEpochIfLastSlot config checks next state = .ok after) :
    next % preset.SLOTS_PER_EPOCH = 0 ∧ processEpoch config checks state = .ok after ∨
      next % preset.SLOTS_PER_EPOCH ≠ 0 ∧ after = state := by
  unfold processEpochIfLastSlot at computed
  split at computed
  · exact .inl ⟨‹_›, computed⟩
  · exact .inr ⟨‹_›, (Except.ok.inj computed).symm⟩

/-- When the next slot starts an epoch, the epoch step is the epoch transition. -/
theorem processEpochIfLastSlot_of_boundary {next : Slot}
    (boundary : next % preset.SLOTS_PER_EPOCH = 0) :
    processEpochIfLastSlot config checks next state = processEpoch config checks state := by
  simp only [processEpochIfLastSlot, boundary, ↓reduceIte]

/-- When the next slot does not start an epoch, the epoch step keeps the state. -/
theorem processEpochIfLastSlot_of_inside {next : Slot}
    (inside : next % preset.SLOTS_PER_EPOCH ≠ 0) :
    processEpochIfLastSlot config checks next state = .ok state := by
  simp only [processEpochIfLastSlot, inside, ↓reduceIte, pure, Except.pure]

/-- One slot step moves the slot on by exactly one. -/
theorem advanceSlot_slot (computed : advanceSlot config checks state = .ok after) :
    after.slot.toNat = state.slot.toNat + 1 := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  exact run.next_toNat

/-- Some count of slot steps moves the slot on by exactly that count. -/
theorem advanceSlots_slot :
    ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        after.slot.toNat = state.slot.toNat + count
  | 0, _, _, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    rw [computed]
    rfl
  | count + 1, _, _, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    rw [advanceSlots_slot count rest, advanceSlot_slot first]
    omega

/-- Some count of slots keeps a relation that each slot keeps. -/
theorem relation_of_advanceSlots
    (R : BeaconState preset fork → BeaconState preset fork → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slot : ∀ {s t : BeaconState preset fork}, advanceSlot config checks s = .ok t → R s t) :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after → R state after
  | 0, state, after, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ refl state
  | count + 1, state, after, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact trans (slot nextOk) (relation_of_advanceSlots R refl trans slot rest)

/-- Some count of slots keeps a property of the state that each slot keeps. -/
theorem invariant_of_advanceSlots (P : BeaconState preset fork → Prop)
    (slot : ∀ {s t : BeaconState preset fork}, P s → advanceSlot config checks s = .ok t → P t)
    {count : Nat} (holds : P state)
    (computed : advanceSlots config checks count state = .ok after) : P after :=
  relation_of_advanceSlots (fun s t => P s → P t) (fun _ => id) (fun one two => two ∘ one)
    (fun ok held => slot held ok) computed holds

/-- Moving to a slot gives a state exactly when the slot is later and the slot steps give it. -/
theorem processSlots_ok_iff {slot : Slot} :
    processSlots config checks state slot = .ok after ↔
      state.slot < slot ∧
        advanceSlots config checks (slot.toNat - state.slot.toNat) state = .ok after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff]
  exact ⟨fun ⟨_, later, advanced⟩ => ⟨later, advanced⟩,
    fun ⟨later, advanced⟩ => ⟨(), later, advanced⟩⟩

/-- Advancing to a later slot keeps a relation that each slot keeps. -/
theorem relation_of_processSlots
    (R : BeaconState preset fork → BeaconState preset fork → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slot : ∀ {s t : BeaconState preset fork}, advanceSlot config checks s = .ok t → R s t)
    {slotTo : Slot} (computed : processSlots config checks state slotTo = .ok after) :
    R state after :=
  relation_of_advanceSlots R refl trans slot (processSlots_ok_iff.mp computed).2

/-- Advancing to a later slot keeps a property of the state that each slot keeps. -/
theorem invariant_of_processSlots (P : BeaconState preset fork → Prop)
    (slot : ∀ {s t : BeaconState preset fork}, P s → advanceSlot config checks s = .ok t → P t)
    {slotTo : Slot} (holds : P state)
    (computed : processSlots config checks state slotTo = .ok after) : P after :=
  invariant_of_advanceSlots P slot holds (processSlots_ok_iff.mp computed).2

/-- Advancing to a slot that is not after the slot of the state fails. -/
theorem processSlots_of_le {slot : Slot} (notAfter : slot ≤ state.slot) :
    processSlots config checks state slot = .error (.slotNotAfter slot state.slot) := by
  have : ¬state.slot < slot := UInt64.not_lt.mpr notAfter
  simp [processSlots, ensure, this, bind, Except.bind]

/-- Advancing to a slot succeeds only when the slot is after that of the state.

The state then ends exactly at that slot. -/
theorem processSlots_slot {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    state.slot < slot ∧ after.slot = slot := by
  obtain ⟨later, advanced⟩ := processSlots_ok_iff.mp computed
  refine ⟨later, UInt64.toNat_inj.mp ?_⟩
  rw [advanceSlots_slot _ advanced]
  have := UInt64.lt_iff_toNat_lt.mp later
  omega

/-- The fields that the payload, or from Gloas the bid, writes in the execution part of a block. -/
structure BlockExecutionWrites (preset : Preset) (fork : Base.Fork) where
  /-- From Bellatrix to Fulu, the header of the latest execution payload. -/
  latestExecutionPayloadHeader :
    During .bellatrix .glamsterdam fork (ExecutionPayloadHeader preset fork)
  /-- From Gloas, the pending payments of the bids, from builders to proposers. -/
  builderPendingPayments : Since .glamsterdam fork (BuilderPendingPayments preset)
  /-- From Gloas, the latest bid for a payload. -/
  latestExecutionPayloadBid : Since .glamsterdam fork (ExecutionPayloadBid preset fork)

/-- The state with the fields of the execution part of a block taken from the writes. -/
abbrev BlockExecutionWrites.apply (writes : BlockExecutionWrites preset fork)
    (state : BeaconState preset fork) : BeaconState preset fork :=
  { state with
    latestExecutionPayloadHeader := writes.latestExecutionPayloadHeader
    builderPendingPayments := writes.builderPendingPayments
    latestExecutionPayloadBid := writes.latestExecutionPayloadBid }

/-- The state after the withdrawals of a block and the fields written after them.

Each comes with the step that gives it. -/
structure BlockExecutionRun (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (body : BeaconBlockBody preset fork) (bellatrix : .bellatrix ≤ fork) where
  /-- The state after the withdrawals. -/
  withdrawn : BeaconState preset fork
  /-- From Capella, the withdrawals give it, with the payload of the body as their argument. -/
  withdrawnOk : ∀ capella : .shapella ≤ fork,
    processWithdrawals state capella (fun before => body.executionPayload ⟨bellatrix, before⟩) =
      .ok withdrawn
  /-- Before Capella, the state after the withdrawals is the state itself. -/
  withdrawnBefore : fork < .shapella → withdrawn = state
  /-- The fields written after the withdrawals. -/
  writes : BlockExecutionWrites preset fork
  /-- From Gloas, the bid step on the state after the withdrawals writes them. -/
  bidOk : ∀ gloas : .glamsterdam ≤ fork,
    processExecutionPayloadBid config checks withdrawn gloas
      (body.signedExecutionPayloadBid gloas) = .ok (writes.apply withdrawn)
  /-- From Bellatrix to Fulu, the payload step writes them whenever it runs. -/
  payloadOk : ∀ execution : .bellatrix ≤ fork ∧ fork < .glamsterdam,
    .shapella ≤ fork ∨ isExecutionEnabled state body execution = true →
    processExecutionPayload config engine withdrawn body execution = .ok (writes.apply withdrawn)
  /-- Before Capella, when execution is not enabled, the writes change nothing. -/
  payloadSkipped : ∀ execution : .bellatrix ≤ fork ∧ fork < .glamsterdam, fork < .shapella →
    isExecutionEnabled state body execution = false → writes.apply withdrawn = withdrawn

/-- The state after the withdrawals with the fields written after them. -/
abbrev BlockExecutionRun.result {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (run : BlockExecutionRun config checks engine state body bellatrix) : BeaconState preset fork :=
  run.writes.apply run.withdrawn

/-- A successful execution part of a block runs its withdrawals, then the payload or the bid.

Before Capella no withdrawals run, and the payload runs only once execution is enabled. -/
theorem processBlockExecution_ok {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    ∃ run : BlockExecutionRun config checks engine state body bellatrix, after = run.result := by
  unfold processBlockExecution at computed
  split at computed
  · -- From Gloas the withdrawals run, then the bid step writes the payments and the latest bid.
    rename_i gloas
    obtain ⟨withdrawn, withdrawnOk, bid⟩ := bind_ok_iff.mp computed
    -- No payload exists from Gloas, so the function given to the withdrawals is the body's.
    have noPayload : (fun before => body.executionPayload ⟨bellatrix, before⟩) =
        fun before => absurd gloas (Nat.not_le_of_lt before) :=
      funext fun before => absurd gloas (Nat.not_le_of_lt before)
    obtain ⟨payments, rfl⟩ := processExecutionPayloadBid_eq bid
    -- The header keeps its value, and the payments and the bid take theirs from the bid step.
    exact ⟨⟨withdrawn, fun _ => noPayload ▸ withdrawnOk,
      fun before => absurd (Nat.le_trans (by decide) gloas) (Nat.not_le_of_lt before),
      ⟨withdrawn.latestExecutionPayloadHeader, payments,
        fun _ => (body.signedExecutionPayloadBid gloas).message⟩, fun _ => bid,
      fun execution => absurd gloas (Nat.not_le_of_lt execution.2),
      fun execution => absurd gloas (Nat.not_le_of_lt execution.2)⟩, rfl⟩
  split at computed
  · -- From Capella to Fulu the withdrawals run, then the payload writes its header.
    rename_i notGloas capella
    obtain ⟨withdrawn, withdrawnOk, paid⟩ := bind_ok_iff.mp computed
    obtain ⟨_, header, _, rfl⟩ := processExecutionPayload_ok paid
    -- The header takes its value from the payload, and the payments and the bid keep theirs.
    exact ⟨⟨withdrawn, fun _ => withdrawnOk,
      fun before => absurd capella (Nat.not_le_of_lt before),
      ⟨fun _ => header, withdrawn.builderPendingPayments, withdrawn.latestExecutionPayloadBid⟩,
      fun gloas => absurd gloas notGloas, fun _ _ => paid,
      fun _ before => absurd capella (Nat.not_le_of_lt before)⟩, rfl⟩
  · -- Before Capella no withdrawals run, and the payload runs once execution is enabled.
    rename_i notGloas notCapella
    dsimp only at computed
    split at computed
    · rename_i enabled
      obtain ⟨_, header, _, rfl⟩ := processExecutionPayload_ok computed
      exact ⟨⟨state, fun capella => absurd capella notCapella, fun _ => rfl,
        ⟨fun _ => header, state.builderPendingPayments, state.latestExecutionPayloadBid⟩,
        fun gloas => absurd gloas notGloas, fun _ _ => computed,
        fun _ _ disabled => absurd enabled (by simp [disabled])⟩, rfl⟩
    · rename_i disabled
      cases computed
      -- Every written field keeps its value.
      exact ⟨⟨state, fun capella => absurd capella notCapella, fun _ => rfl,
        ⟨state.latestExecutionPayloadHeader, state.builderPendingPayments,
          state.latestExecutionPayloadBid⟩, fun gloas => absurd gloas notGloas,
        fun _ ran => ran.elim (fun capella => absurd capella notCapella)
          (fun enabled => absurd enabled disabled),
        fun _ _ _ => rfl⟩, rfl⟩

/-- From Bellatrix: given a run, the execution part of a block succeeds and returns its result. -/
theorem processBlockExecution_eq_result {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (run : BlockExecutionRun config checks engine state body bellatrix) :
    processBlockExecution config checks engine state body bellatrix = .ok run.result := by
  unfold processBlockExecution
  -- The result is the state after the withdrawals with the writes of the run.
  show _ = Except.ok (run.writes.apply run.withdrawn)
  split
  · -- From Gloas the withdrawals run, then the bid step writes the fields.
    rename_i gloas
    -- No payload exists from Gloas, so the function given to the withdrawals is the body's.
    have noPayload : (fun before => absurd gloas (Nat.not_le_of_lt before) :
          Until .glamsterdam fork (ExecutionPayload preset fork)) =
        fun before => body.executionPayload ⟨bellatrix, before⟩ :=
      funext fun before => absurd gloas (Nat.not_le_of_lt before)
    simp only [noPayload, run.withdrawnOk (Nat.le_trans (by decide) gloas), bind, Except.bind]
    exact run.bidOk gloas
  split
  · -- From Capella to Fulu the withdrawals run, then the payload writes the fields.
    rename_i notGloas capella
    simp only [run.withdrawnOk capella, bind, Except.bind]
    exact run.payloadOk _ (.inl capella)
  · -- Before Capella no withdrawals run, so the state after them is the state itself.
    rename_i notGloas notCapella
    have unchanged := run.withdrawnBefore (Nat.lt_of_not_le notCapella)
    dsimp only
    rw [unchanged]
    split
    · -- Once execution is enabled, the payload writes the fields.
      rename_i enabled
      have paid := run.payloadOk _ (.inr enabled)
      rw [unchanged] at paid
      exact paid
    · -- Otherwise the writes change nothing.
      rename_i disabled
      have skipped := run.payloadSkipped _ (Nat.lt_of_not_le notCapella)
        (Bool.eq_false_iff.mpr disabled)
      rw [unchanged] at skipped
      rw [skipped]
      rfl

/-- A successful execution part of a block keeps a relation that its withdrawals keep. -/
theorem processBlockExecution_of_writes
    -- A relation between two states of the fork.
    (step : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from `state` to itself.
    (refl : step state state)
    -- The relation is transitive.
    (trans : ∀ {first second third}, step first second → step second third → step first third)
    -- It holds across the withdrawals from `state`, from Capella on.
    (withdrawals : ∀ {withdrawn} {capella : .shapella ≤ fork}
      {payload : Until .glamsterdam fork (ExecutionPayload preset fork)},
      processWithdrawals state capella payload = .ok withdrawn → step state withdrawn)
    -- It holds across any write of the fields written after the withdrawals.
    (writes : ∀ (middle : BeaconState preset fork) (written : BlockExecutionWrites preset fork),
      step middle (written.apply middle))
    -- A block body, from Bellatrix on.
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    -- The execution part of the block takes `state` to `after`.
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    -- The relation holds from `state` to `after`.
    step state after := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok computed
  -- Before Capella no withdrawals run, so the state they leave is the state itself.
  have first : step state run.withdrawn := by
    by_cases capella : .shapella ≤ fork
    · exact withdrawals (run.withdrawnOk capella)
    · rw [run.withdrawnBefore (Nat.lt_of_not_le capella)]
      exact refl
  exact trans first (writes _ _)

/-- The states that a block reaches in the steps before its operations, each with its step.

Where the fork does not run a step, the state after that step is the state before it. -/
structure StateBeforeOperationsRun (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) where
  /-- The state after the payload of the parent block. -/
  parented : BeaconState preset fork
  /-- From Gloas, the parent payload step succeeds from the state before the block. -/
  parentedOk : ∀ gloas : .glamsterdam ≤ fork,
    processParentExecutionPayload config checks state gloas block.body = .ok parented
  /-- Before Gloas, no parent payload step runs, so it is the state before the block. -/
  parentedBefore : fork < .glamsterdam → parented = state
  /-- The state after the header. -/
  headed : BeaconState preset fork
  /-- The header step succeeds from the state after the parent payload. -/
  headedOk : processBlockHeader parented block = .ok headed
  /-- The state after the execution part. -/
  executed : BeaconState preset fork
  /-- From Bellatrix, the execution part succeeds from the state after the header. -/
  executedOk : ∀ bellatrix : .bellatrix ≤ fork,
    processBlockExecution config checks engine headed block.body bellatrix = .ok executed
  /-- Before Bellatrix, no execution part runs, so it is the state after the header. -/
  executedBefore : fork < .bellatrix → executed = headed
  /-- The state after the RANDAO reveal. -/
  revealed : BeaconState preset fork
  /-- The RANDAO step succeeds from the state after the execution part. -/
  revealedOk : processRandao config checks executed block.body = .ok revealed
  /-- The state after the vote on the deposit contract. -/
  voted : BeaconState preset fork
  /-- Before Heze, the vote step succeeds from the state after the RANDAO reveal. -/
  votedOk : ∀ early : fork < .hegota, processEth1Data early revealed block.body = .ok voted
  /-- From Heze, no vote step runs, so it is the state after the RANDAO reveal. -/
  votedSkipped : .hegota ≤ fork → voted = revealed

/-- The state at which a block starts its operations: the state after the vote, if one runs. -/
abbrev StateBeforeOperationsRun.result {block : BeaconBlock preset fork}
    (run : StateBeforeOperationsRun config checks engine state block) : BeaconState preset fork :=
  run.voted

/-- At every fork, the parent payload step of a block returns the state that its run records. -/
theorem StateBeforeOperationsRun.parentedStepOk {block : BeaconBlock preset fork}
    (run : StateBeforeOperationsRun config checks engine state block) :
    (if gloas : .glamsterdam ≤ fork then
      processParentExecutionPayload config checks state gloas block.body
    else pure state) = .ok run.parented := by
  split
  · exact run.parentedOk _
  · -- Before Gloas no parent payload runs, so the state after it is the state itself.
    rename_i gloas
    rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
    rfl

/-- When the steps of a block before its operations succeed, a run of them gives the same state.

The parent payload runs from Gloas, the execution part from Bellatrix, and the vote before Heze.
-/
theorem stateBeforeOperations_ok {block : BeaconBlock preset fork}
    (computed : stateBeforeOperations config checks engine state block = .ok after) :
    ∃ run : StateBeforeOperationsRun config checks engine state block, after = run.result := by
  simp only [stateBeforeOperations, bind_ok_iff] at computed
  obtain ⟨parented, parentedOk, headed, headedOk, executed, executedOk, revealed, revealedOk,
    votedOk⟩ := computed
  refine ⟨⟨parented, fun gloas => ?_, fun early => ?_, headed, headedOk, executed,
    fun bellatrix => ?_, fun early => ?_, revealed, revealedOk, after, fun early => ?_,
    fun heze => ?_⟩, rfl⟩
  -- A step under a fork bound runs on one side of the bound, and keeps the state on the other.
  · simpa only [gloas, ↓reduceDIte] using parentedOk
  · have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simp only [notGloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at parentedOk
    exact parentedOk.symm
  · simpa only [bellatrix, ↓reduceDIte] using executedOk
  · have notBellatrix : ¬ .bellatrix ≤ fork := Nat.not_le_of_lt early
    simp only [notBellatrix, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at executedOk
    exact executedOk.symm
  · simpa only [early, ↓reduceDIte] using votedOk
  · have dropped : ¬ fork < .hegota := Nat.not_lt_of_le heze
    simp only [dropped, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at votedOk
    exact votedOk.symm

/-- Given a run, the steps of a block before its operations succeed and return its result. -/
theorem stateBeforeOperations_eq_result {block : BeaconBlock preset fork}
    (run : StateBeforeOperationsRun config checks engine state block) :
    stateBeforeOperations config checks engine state block = .ok run.result := by
  -- Before Bellatrix the execution part returns the state after the header.
  have executed : (if bellatrix : .bellatrix ≤ fork then
      processBlockExecution config checks engine run.headed block.body bellatrix
    else pure run.headed) = .ok run.executed := by
    split
    · exact run.executedOk _
    · rename_i bellatrix
      rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
      rfl
  -- From Heze no vote runs, so the result is the state after the RANDAO reveal.
  have voted : (if early : fork < .hegota then processEth1Data early run.revealed block.body
      else pure run.revealed) = .ok run.voted := by
    split
    · exact run.votedOk _
    · rename_i early
      rw [run.votedSkipped (Nat.le_of_not_lt early)]
      rfl
  simp only [stateBeforeOperations, bind_ok_iff]
  exact ⟨_, run.parentedStepOk, _, run.headedOk, _, executed, _, run.revealedOk, voted⟩

/-- The signature check of a block passes exactly when its proposer's signature verifies.

It needs that only when the result is validated; otherwise it always passes. -/
theorem checkBlockSignature_eq_ok_iff {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} :
    checkBlockSignature validateResult config checks state signed = .ok () ↔
      (validateResult = true → verifyBlockSignature config checks state signed = .ok true) := by
  cases validateResult <;>
    simp [checkBlockSignature, bind_ok_iff, ensure_ok_iff, pure, Except.pure]

/-- The state root check of a block passes exactly when the root of the state is its state root.

It needs that only when the result is validated; otherwise it always passes. -/
theorem checkStateRoot_eq_ok_iff {block : BeaconBlock preset fork} {validateResult : Bool} :
    checkStateRoot validateResult state block = .ok () ↔
      (validateResult = true → hashTreeRoot state = .ok block.stateRoot) := by
  cases validateResult
  · simp [checkStateRoot, pure, Except.pure]
  · simp only [checkStateRoot, ↓reduceIte, bind_ok_iff, ensure_ok_iff, liftSsz_ok, forall_const]
    constructor
    · rintro ⟨root, rootOk, same⟩
      rw [rootOk, same]
    · exact fun rootOk => ⟨_, rootOk, rfl⟩

/-- The state after a valid signed block, with the step that gives it.

When the result is validated, the two checks of the block come with their facts. -/
structure ApplySignedBlockRun (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (signed : SignedBeaconBlock preset fork) (validateResult : Bool) where
  /-- When the result is validated, the signature check, on the state before the block, is true. -/
  signatureOk : validateResult = true →
    verifyBlockSignature config checks state signed = .ok true
  /-- The state after the block. -/
  processed : BeaconState preset fork
  /-- The processing of the block, from the state before the block, succeeds. -/
  processedOk : processBlock config checks engine state signed.message = .ok processed
  /-- When the result is validated, the hashing of the state after it gives its state root. -/
  rootOk : validateResult = true → hashTreeRoot processed = .ok signed.message.stateRoot

/-- The state after a valid signed block. -/
abbrev ApplySignedBlockRun.result {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (run : ApplySignedBlockRun config checks engine state signed validateResult) :
    BeaconState preset fork :=
  run.processed

/-- A successful application of a signed block gives a run whose result is the state it returns.

When the result is validated, the run holds that the signature and state root checks pass. -/
theorem applySignedBlock_steps {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
    ∃ run : ApplySignedBlockRun config checks engine state signed validateResult,
      after = run.result := by
  simp only [applySignedBlock, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, signatureOk, processed, processedOk, _, rootOk, rfl⟩ := computed
  refine ⟨⟨fun validate => ?_, processed, processedOk, fun validate => ?_⟩, rfl⟩
  -- When the result is validated, the signature check passes only if the signature verifies.
  · simp only [checkBlockSignature, validate, ↓reduceIte, bind_ok_iff, ensure_ok_iff]
      at signatureOk
    obtain ⟨verified, verifiedOk, _, rfl, _⟩ := signatureOk
    exact verifiedOk
  · simp only [checkStateRoot, validate, ↓reduceIte, bind_ok_iff, ensure_ok_iff, liftSsz_ok]
      at rootOk
    obtain ⟨root, rootOk, same⟩ := rootOk
    -- And the root check passes only on the state root of the block.
    rw [rootOk, same]

/-- Given a run, the signed block applies to the state and returns the result of the run. -/
theorem applySignedBlock_eq_result {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (run : ApplySignedBlockRun config checks engine state signed validateResult) :
    applySignedBlock config checks engine state signed validateResult = .ok run.result := by
  -- Without validation the two checks are skipped, and with it the facts of the run pass them.
  cases validateResult
  · simp only [applySignedBlock, checkBlockSignature, checkStateRoot, run.processedOk,
      Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  · simp only [applySignedBlock, checkBlockSignature, checkStateRoot, run.signatureOk rfl,
      run.processedOk, run.rootOk rfl, liftSsz, Except.mapError, ensure, ↓reduceIte, bind,
      Except.bind, pure, Except.pure]

/-- A successful advance to the slot of the signed block, followed by its application. -/
structure StateTransitionRun (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (signed : SignedBeaconBlock preset fork) (validateResult : Bool) where
  /-- The state at the slot of the block. -/
  advanced : BeaconState preset fork
  /-- The processing of the slots up to the slot of the block, from the state, succeeds. -/
  advancedOk : processSlots config checks state signed.message.slot = .ok advanced
  /-- The application of the signed block to the state at its slot. -/
  block : ApplySignedBlockRun config checks engine advanced signed validateResult

/-- The state after a valid signed block. -/
abbrev StateTransitionRun.result {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (run : StateTransitionRun config checks engine state signed validateResult) :
    BeaconState preset fork :=
  run.block.result

/-- The state that a valid signed block runs on is at the slot of the block. -/
theorem StateTransitionRun.advanced_slot {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (run : StateTransitionRun config checks engine state signed validateResult) :
    run.advanced.slot = signed.message.slot :=
  (processSlots_slot run.advancedOk).2

/-- A successful transition of a signed block gives a run whose result is the state it returns.

When the result is validated, the run holds that the signature and state root checks pass. -/
theorem stateTransition_steps {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    ∃ run : StateTransitionRun config checks engine state signed validateResult,
      after = run.result := by
  simp only [stateTransition, bind_ok_iff] at computed
  obtain ⟨advanced, advancedOk, applied⟩ := computed
  obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
  exact ⟨⟨advanced, advancedOk, blockRun⟩, rfl⟩

/-- Given a run, the signed block applies to the state at its slot and returns the result. -/
theorem StateTransitionRun.applied {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (run : StateTransitionRun config checks engine state signed validateResult) :
    applySignedBlock config checks engine run.advanced signed validateResult = .ok run.result :=
  applySignedBlock_eq_result run.block

/-- Given a run, the transition of a signed block succeeds and returns its result. -/
theorem stateTransition_eq_result {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (run : StateTransitionRun config checks engine state signed validateResult) :
    stateTransition config checks engine state signed validateResult = .ok run.result := by
  simp only [stateTransition, run.advancedOk, run.applied, bind, Except.bind]

/-- The state transition of a block keeps a relation that each slot and each block keep. -/
theorem relation_of_stateTransition
    -- A relation between two states of the fork.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across each slot.
    (slot : ∀ {s t : BeaconState preset fork}, advanceSlot config checks s = .ok t → R s t)
    -- It holds across the processing of any block.
    (block : ∀ {s t : BeaconState preset fork} {b : BeaconBlock preset fork},
      processBlock config checks engine s b = .ok t → R s t)
    -- A signed block, and whether to validate the result.
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The state transition takes `state` to `after`.
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact trans (relation_of_processSlots R refl trans slot run.advancedOk)
    (block run.block.processedOk)

end EthLib.Consensus
