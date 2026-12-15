module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
public import EthLib.Consensus.Proofs.DirectSafety.Apriori
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.BoundMono

/-!
# Evidence from the anchor through the a priori drift

The evidence alternatives of the historical statements count drift along two runs from the anchor.

This module reads each of them through the a priori drift of the anchor, at every fork.

That drift reads only the anchor state and the horizon.

It keeps the runs and the held states, and drops the conflict between the checkpoints.

The two start theorems of the rule then end in that form.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- The direct-safety bound on two runs from the anchor with the a priori drift, or hash evidence.

The drift is read at the anchor, at the later of `epoch` and the epoch before the anchor's.

It takes the churns of Gloas exactly when the anchor's fork is Gloas or later. -/
def AnchorAprioriBound {g a b : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (left : Run config checks ⟨fork, anchorState⟩ a)
    (right : Run config checks ⟨fork, anchorState⟩ b) (epoch : Nat) : Prop :=
  -- The unslashed stake at the anchor is at most three times the accountable stake.
  stake (DirectSafety.effectiveWeight anchorState) (DirectSafety.unslashedKeys anchorState) ≤
      3 * stake (DirectSafety.effectiveWeight anchorState)
        (DirectSafety.accountableKeys pre left right) +
      -- The bound adds twice the a priori drift, which reads only the anchor state and the epoch.
      --
      -- When the guard of the drift fails at that epoch, the drift is the unslashed stake.
      --
      -- The bound then says nothing.
      2 * DirectSafety.Apriori.driftWith (config := config) (decide (.glamsterdam ≤ fork))
        ⟨fork, anchorState⟩ (max epoch ((getCurrentEpoch anchorState).toNat - 1)) ∨
    -- Otherwise SHA-256 collides in the root of a header of the runs, or a root is zero.
    DirectSafety.HashEvidence ((pre.append left).hashObjects ++ (pre.append right).hashObjects)

/-- The bound at an epoch gives the bound at every later epoch.

Under the guard of the later epoch the drift grows with the epoch.

Otherwise the drift of the later epoch is the unslashed stake, and the bound holds outright. -/
theorem AnchorAprioriBound.mono {g a b : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩}
    {left : Run config checks ⟨fork, anchorState⟩ a}
    {right : Run config checks ⟨fork, anchorState⟩ b} {epoch epoch' : Nat} (le : epoch ≤ epoch')
    (bound : AnchorAprioriBound pre left right epoch) :
    AnchorAprioriBound pre left right epoch' := by
  rcases bound with bound | hash
  · refine .inl ?_
    by_cases guard : DirectSafety.Apriori.aprioriGuardAtWith config (decide (.glamsterdam ≤ fork))
      ⟨fork, anchorState⟩ (max epoch' ((getCurrentEpoch anchorState).toNat - 1))
    · -- The guard of the later window gives a larger drift.
      have grows := DirectSafety.Apriori.driftWith_mono (config := config)
        (decide (.glamsterdam ≤ fork)) ⟨fork, anchorState⟩
        (high := max epoch ((getCurrentEpoch anchorState).toNat - 1)) (by omega) guard
      exact Nat.le_trans bound (Nat.add_le_add_left (Nat.mul_le_mul_left 2 grows) _)
    · -- Without the guard, the drift is the unslashed stake.
      have fallback : stake (DirectSafety.effectiveWeight anchorState)
          (DirectSafety.unslashedKeys anchorState) =
          DirectSafety.Apriori.driftWith (config := config) (decide (.glamsterdam ≤ fork))
            ⟨fork, anchorState⟩ (max epoch' ((getCurrentEpoch anchorState).toNat - 1)) :=
        DirectSafety.Apriori.stake_eq_driftWith_of_not_guard _ _ _ guard
      omega
  · exact .inr hash

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock
  assignment genesisTimeMs) J}

/-- Two runs from the anchor to states held by honest stores give the a priori bound at the horizon.

The stores are at events by the time. -/
def AnchorAprioriEvidence {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩) (horizon : Epoch) (time : Nat) : Prop :=
  ∃ a ∈ J, ∃ b ∈ J, ∃ i j, (e.world i).time ≤ time ∧ (e.world j).time ≤ time ∧
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩),
      (∃ r : Root, ((e.world i).state a).blockStates[r]? = some ⟨fork, stateA⟩) ∧
      (∃ r : Root, ((e.world j).state b).blockStates[r]? = some ⟨fork, stateB⟩) ∧
      -- The bound reads the drift at the horizon.
      --
      -- When the guard of the drift fails there, the bound says nothing.
      AnchorAprioriBound pre left right horizon.toNat

/-- The epoch of a state that an honest store holds by `last` is within the horizon. -/
theorem Execution.heldState_epoch_le_horizon {anchor : Store preset}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) {horizon : Epoch} {last : Nat}
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    {w : ValidatorIndex} (member : w ∈ J) {k : Nat} (time : (e.world k).time ≤ last)
    {root : Root} {state : BeaconState preset fork}
    (held : ((e.world k).state w).blockStates[root]? = some ⟨fork, state⟩) :
    getCurrentEpoch state ≤ horizon := by
  have forward := e.forwardReachableWith
    (fun a ha => (anchored a ha) ▸ Store.ForwardReachableWith.anchor anchorStore) k w member
  obtain ⟨current, currentOk, _, _⟩ := forward.forwardReachable.slots_le_current
    slots (UInt64.le_of_eq anchorSlot)
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The held state is at most the store's epoch, which the horizon bounds.
  have stateLe := forward.forwardReachable.blockState_epoch_le_current slots
    (UInt64.le_of_eq anchorSlot) epochOk root state held
  exact UInt64.le_trans stateLe (bounded w member k _ time epochOk)

/-- The anchor's epoch is within the horizon, given an honest store at an event by `last`. -/
theorem Execution.anchor_epoch_le_horizon {anchor : Store preset}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) {horizon : Epoch} {last : Nat}
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    {w : ValidatorIndex} (member : w ∈ J) {k : Nat} (time : (e.world k).time ≤ last) :
    getCurrentEpoch anchorState ≤ horizon := by
  have forward := e.forwardReachableWith
    (fun a ha => (anchored a ha) ▸ Store.ForwardReachableWith.anchor anchorStore) k w member
  obtain ⟨current, currentOk, blocks, -⟩ := forward.forwardReachable.slots_le_current
    slots (UInt64.le_of_eq anchorSlot)
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The store holds the anchor block, so the anchor's slot is at most the current slot.
  obtain ⟨_, -, held⟩ := forward.forwardReachable.reachable.anchor_known
  have slotLe : anchorBlock.slot ≤ current := blocks _ _ held
  rw [anchorSlot] at slotLe
  refine UInt64.le_trans ?_ (bounded w member k _ time epochOk)
  rw [UInt64.le_iff_toNat_le]
  exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp slotLe)

/-- The justified epoch of a state that an honest store holds by `last` is within the horizon. -/
theorem Execution.heldJustified_epoch_le_horizon {anchor : Store preset}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) {horizon : Epoch} {last : Nat}
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    {w : ValidatorIndex} (member : w ∈ J) {k : Nat} (time : (e.world k).time ≤ last)
    {root : Root} {state : BeaconState preset fork}
    (held : ((e.world k).state w).blockStates[root]? = some ⟨fork, state⟩) :
    state.currentJustifiedCheckpoint.epoch ≤ horizon := by
  have forward := e.forwardReachableWith
    (fun a ha => (anchored a ha) ▸ Store.ForwardReachableWith.anchor anchorStore) k w member
  -- The justified epoch is at most the previous epoch of the state, which is within the horizon.
  have settled := ((forward.forwardReachable.reachable.ordered sound).2 held).settled
  exact UInt64.le_trans (UInt64.le_trans settled (getPreviousEpoch_le _))
    (e.heldState_epoch_le_horizon anchorStore anchored anchorSlot slots bounded member time held)

/-- From Gloas, a held state of an honest store by `last` has at most `2^40` keys.

The state ends a run from the anchor; it reads the anchor's room through the horizon.

It also reads a registry limit of at most `2^40`. -/
theorem Execution.heldState_registry_small {anchor : Store preset}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) {horizon : Epoch} {last : Nat}
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- From Gloas the anchor's registry leaves room for the deposits through the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    {w : ValidatorIndex} (member : w ∈ J) {k : Nat} (time : (e.world k).time ≤ last)
    {state : BeaconState preset fork} (reached : ∃ r : Root,
      ((e.world k).state w).blockStates[r]? = some ⟨fork, state⟩)
    (run : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩) :
    .glamsterdam ≤ fork → state.validators.data.size ≤ 2 ^ 40 := fun gloas => by
  obtain ⟨root, held⟩ := reached
  have inHorizon := e.heldState_epoch_le_horizon anchorStore anchored anchorSlot slots bounded
    member time held
  exact Nat.le_trans (run.registryWithinLimit_of_room inHorizon room) (small gloas)

/-- Cross-store direct-safety evidence gives the a priori bound from the anchor, at every fork. -/
theorem CrossStoreDirectSafetyEvidence.apriori {anchor : Store preset}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩} {last : Nat}
    (evidence : CrossStoreDirectSafetyEvidence (e := e) pre last)
    -- Honest stores start from the anchor, whose block and state share a slot.
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through `last`, honest stores read epochs within the horizon.
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The run to the anchor starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the anchor's registry leaves room through the horizon.
    --
    -- Assume also that from Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- From PQ, assume that no two keys of the run to the anchor derive one legacy key.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to the anchor fits that delay.
    (backlog : .pq ≤ fork → pre.ConsolidationBacklogsBounded) :
    AnchorAprioriEvidence (e := e) pre horizon last := by
  obtain ⟨a, honestA, b, honestB, i, j, timeA, timeB, second, selected, -, -, stateA, stateB,
    left, right, -, -, heldA, heldB, -, -, bound⟩ := evidence
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  -- The second checkpoint is justified or unrealized justified, so within the horizon.
  have inHorizon : second.epoch ≤ horizon := by
    have within := e.justified_epoch_le_horizon anchorStore anchored sound anchorSlot slots
      bounded b honestB j timeB
    rcases selected with rfl | rfl
    · exact within.1
    · exact within.2
  exact ⟨a, honestA, b, honestB, i, j, timeA, timeB, stateA, stateB, left, right, heldA, heldB,
    AnchorAprioriBound.mono (UInt64.le_iff_toNat_le.mp inHorizon)
      (bound.aprioriWith_of_any genesis parameters caps aligned twoSlots _
        (fun off => Nat.lt_of_not_le (of_decide_eq_false off))
        (fun off => Nat.lt_of_not_le (of_decide_eq_false off))
        (e.heldState_registry_small anchorStore anchored anchorSlot slots bounded room small honestA
          timeA heldA left)
        (e.heldState_registry_small anchorStore anchored anchorSlot slots bounded room small honestB
          timeB heldB right)
        (Nat.lt_or_ge _ _) (Nat.lt_or_ge _ _)
        (pre.not_legacyKeyCollision_of_pq_le keys) delays backlog)⟩

/-- Cross-store justified evidence gives the a priori bound from the anchor, at every fork. -/
theorem CrossStoreJustifiedEvidence.apriori {anchor : Store preset}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩} {last : Nat}
    (evidence : CrossStoreJustifiedEvidence (e := e) pre last)
    -- Honest stores start from the anchor, whose block and state share a slot.
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through `last`, honest stores read epochs within the horizon.
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The run to the anchor starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the anchor's registry leaves room through the horizon.
    --
    -- Assume also that from Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- From PQ, assume that no two keys of the run to the anchor derive one legacy key.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to the anchor fits that delay.
    (backlog : .pq ≤ fork → pre.ConsolidationBacklogsBounded) :
    AnchorAprioriEvidence (e := e) pre horizon last := by
  obtain ⟨a, honestA, b, honestB, i, j, timeA, timeB, first, second, selected, -, -, -,
    stateA, stateB, left, right, -, -, heldA, heldB, -, -, bound⟩ := evidence
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  -- The first checkpoint is justified or unrealized justified, so within the horizon.
  have inHorizon : first.epoch ≤ horizon := by
    have within := e.justified_epoch_le_horizon anchorStore anchored sound anchorSlot slots
      bounded a honestA i timeA
    rcases selected with rfl | rfl
    · exact within.1
    · exact within.2
  exact ⟨a, honestA, b, honestB, i, j, timeA, timeB, stateA, stateB, left, right, heldA, heldB,
    AnchorAprioriBound.mono (UInt64.le_iff_toNat_le.mp inHorizon)
      (bound.aprioriWith_of_any genesis parameters caps aligned twoSlots _
        (fun off => Nat.lt_of_not_le (of_decide_eq_false off))
        (fun off => Nat.lt_of_not_le (of_decide_eq_false off))
        (e.heldState_registry_small anchorStore anchored anchorSlot slots bounded room small honestA
          timeA heldA left)
        (e.heldState_registry_small anchorStore anchored anchorSlot slots bounded room small honestB
          timeB heldB right)
        (Nat.lt_or_ge _ _) (Nat.lt_or_ge _ _)
        (pre.not_legacyKeyCollision_of_pq_le keys) delays backlog)⟩

/-- Historical direct-safety evidence gives the a priori bound from the anchor, at every fork. -/
theorem HistoricalDirectSafetyEvidence.apriori {anchor : Store preset}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩} {last : Nat}
    (evidence : HistoricalDirectSafetyEvidence (e := e) pre last)
    -- Honest stores start from the anchor, whose block and state share a slot.
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through `last`, honest stores read epochs within the horizon.
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The run to the anchor starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the anchor's registry leaves room through the horizon.
    --
    -- Assume also that from Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- From PQ, assume that no two keys of the run to the anchor derive one legacy key.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to the anchor fits that delay.
    (backlog : .pq ≤ fork → pre.ConsolidationBacklogsBounded) :
    AnchorAprioriEvidence (e := e) pre horizon last := by
  obtain ⟨w, honest, i, k, ordered, timeK, -, -, stateA, stateB, left, right, -, -, heldA, heldB,
    -, -, bound⟩ := evidence
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  -- The earlier event is also by the time.
  have timeI : (e.world i).time ≤ last := (e.monotone_time ordered).trans timeK
  have inHorizon := (e.justified_epoch_le_horizon anchorStore anchored sound anchorSlot slots
    bounded w honest k timeK).1
  exact ⟨w, honest, w, honest, i, k, timeI, timeK, stateA, stateB, left, right, heldA, heldB,
    AnchorAprioriBound.mono (UInt64.le_iff_toNat_le.mp inHorizon)
      (bound.aprioriWith_of_any genesis parameters caps aligned twoSlots _
        (fun off => Nat.lt_of_not_le (of_decide_eq_false off))
        (fun off => Nat.lt_of_not_le (of_decide_eq_false off))
        (e.heldState_registry_small anchorStore anchored anchorSlot slots bounded room small honest
          timeI heldA left)
        (e.heldState_registry_small anchorStore anchored anchorSlot slots bounded room small honest
          timeK heldB right)
        (Nat.lt_or_ge _ _) (Nat.lt_or_ge _ _)
        (pre.not_legacyKeyCollision_of_pq_le keys) delays backlog)⟩

/-- Held-state finality evidence gives the a priori bound from the anchor, at every fork. -/
theorem HeldStateFinalityEvidence.apriori {anchor : Store preset}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩} {last : Nat}
    (evidence : HeldStateFinalityEvidence (e := e) pre last)
    -- Honest stores start from the anchor, whose block and state share a slot.
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through `last`, honest stores read epochs within the horizon.
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The run to the anchor starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the anchor's registry leaves room through the horizon.
    --
    -- Assume also that from Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- From PQ, assume that no two keys of the run to the anchor derive one legacy key.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to the anchor fits that delay.
    (backlog : .pq ≤ fork → pre.ConsolidationBacklogsBounded) :
    AnchorAprioriEvidence (e := e) pre horizon last := by
  obtain ⟨a, honestA, b, honestB, i, j, timeA, timeB, stateA, stateB, left, right, -, -, heldA,
    heldB, -, -, -, -, bound⟩ := evidence
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  -- The held state's justified epoch is within the horizon.
  obtain ⟨root, held⟩ := heldB
  have inHorizon := e.heldJustified_epoch_le_horizon anchorStore anchored sound anchorSlot slots
    bounded honestB timeB held
  exact ⟨a, honestA, b, honestB, i, j, timeA, timeB, stateA, stateB, left, right, heldA,
    ⟨root, held⟩,
    AnchorAprioriBound.mono (UInt64.le_iff_toNat_le.mp inHorizon)
      (bound.aprioriWith_of_any genesis parameters caps aligned twoSlots _
        (fun off => Nat.lt_of_not_le (of_decide_eq_false off))
        (fun off => Nat.lt_of_not_le (of_decide_eq_false off))
        (e.heldState_registry_small anchorStore anchored anchorSlot slots bounded room small honestA
          timeA heldA left)
        (e.heldState_registry_small anchorStore anchored anchorSlot slots bounded room small honestB
          timeB ⟨root, held⟩ right)
        (Nat.lt_or_ge _ _) (Nat.lt_or_ge _ _)
        (pre.not_legacyKeyCollision_of_pq_le keys) delays backlog)⟩

/-- From the next slot, up-to-date honest heads descend from an honest caller's finalized root.

Otherwise two honest stores collide, or the a priori evidence from the anchor holds.

That is the bound with twice the anchor's drift, or hash evidence.

It says nothing where the guard of the drift fails at the epoch that the bound reads.

That epoch is the later of the horizon and the epoch before the anchor's. -/
theorem Execution.finalized_ancestor_of_heads_or_apriori
    {Δ last : ℕ} {anchor : Store preset} {horizon : Epoch} {g : ForkedBeaconState preset}
    -- The anchor state is reached by a run from genesis.
    (pre : Run config checks g ⟨fork, anchorState⟩) (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the anchor's registry leaves room through the horizon.
    --
    -- Assume also that from Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- From PQ, assume that no two keys of the run to the anchor derive one legacy key.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to the anchor fits that delay.
    (backlog : .pq ≤ fork → pre.ConsolidationBacklogsBounded)
    (sync : e.Synchronous Δ)
    (admitted : BlocksAdmitted e 0 Δ last) (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores start from the anchor, whose block and state share a slot that starts an epoch.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through `last`, honest stores read epochs within the horizon and hold nonzero state roots.
    --
    -- They lack the anchor's parent, hold states before the next fork and meet both stake floors.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (roots : HeldBlockStateRootsNonzero (e := e) last) (absent : AnchorParentAbsent (e := e) last)
    (early : HeldStatesBeforeUpgrade (e := e) last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    {s next : Slot} {begin following : UInt64}
    -- The caller's event is at the computed start of slot `s`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs s = .ok begin)
    (atStart : (e.world n).time = begin.toNat) (nextOk : addChecked s 1 = .ok next)
    -- The receiver's event is from the start of the next slot through `last`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (afterNext : following.toNat ≤ (e.world k).time) (byLast : (e.world k).time ≤ last)
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {head : ForkChoiceNode} (headOk : ((e.world k).state w).getHead config fork = .ok head) :
    ((e.world k).state w).isAncestor fork head
        ⟨((e.world n).state u).finalizedCheckpoint.root, .pending⟩ = .ok true ∨
      HonestCollision (e := e) last ∨ AnchorAprioriEvidence (e := e) pre horizon last := by
  rcases e.finalized_ancestor_of_heads_or_evidence pre
      (pre.not_legacyKeyCollision_of_pq_le keys) genesis
      parameters sync admitted fits anchored start anchorSlot boundary
      slots bounded roots absent early enough terminal caller
      receiver beginOk atStart nextOk followingOk afterNext byLast ready headOk with
    descends | collision | direct
  · exact .inl descends
  · exact .inr (.inl collision)
  · exact .inr (.inr (direct.apriori anchored start anchorSlot slots bounded genesis parameters
      caps aligned twoSlots room small keys delays backlog))

/-- The finalized root lies on the heads, or evidence holds, with the room of genesis from Gloas.

The run from genesis to the anchor carries that room to the anchor. -/
theorem Execution.finalized_ancestor_of_heads_or_apriori_of_genesisRoom
    {Δ last : ℕ} {anchor : Store preset} {horizon : Epoch} {g : ForkedBeaconState preset}
    -- The anchor state is reached by a run from genesis.
    (pre : Run config checks g ⟨fork, anchorState⟩) (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the registry of genesis leaves room through the horizon.
    --
    -- Assume also that from Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (genesisRoom : .glamsterdam ≤ fork → GenesisRegistryRoom preset g.state horizon.toNat)
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- From PQ, assume that no two keys of the run to the anchor derive one legacy key.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to the anchor fits that delay.
    (backlog : .pq ≤ fork → pre.ConsolidationBacklogsBounded)
    (sync : e.Synchronous Δ)
    (admitted : BlocksAdmitted e 0 Δ last) (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores start from the anchor, whose block and state share a slot that starts an epoch.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through `last`, honest stores read epochs within the horizon and hold nonzero state roots.
    --
    -- They lack the anchor's parent, hold states before the next fork and meet both stake floors.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (roots : HeldBlockStateRootsNonzero (e := e) last) (absent : AnchorParentAbsent (e := e) last)
    (early : HeldStatesBeforeUpgrade (e := e) last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    {s next : Slot} {begin following : UInt64}
    -- The caller's event is at the computed start of slot `s`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs s = .ok begin)
    (atStart : (e.world n).time = begin.toNat) (nextOk : addChecked s 1 = .ok next)
    -- The receiver's event is from the start of the next slot through `last`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (afterNext : following.toNat ≤ (e.world k).time) (byLast : (e.world k).time ≤ last)
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {head : ForkChoiceNode} (headOk : ((e.world k).state w).getHead config fork = .ok head) :
    ((e.world k).state w).isAncestor fork head
        ⟨((e.world n).state u).finalizedCheckpoint.root, .pending⟩ = .ok true ∨
      HonestCollision (e := e) last ∨ AnchorAprioriEvidence (e := e) pre horizon last :=
  e.finalized_ancestor_of_heads_or_apriori
    (room := fun gloas => anchorRegistryRoom_of_run pre (by omega)
      (UInt64.le_iff_toNat_le.mp
        (e.anchor_epoch_le_horizon anchored start anchorSlot slots bounded receiver byLast))
      (genesisRoom gloas))
    pre genesis parameters caps aligned twoSlots small keys delays backlog sync admitted fits
    anchored start anchorSlot boundary slots bounded roots absent early enough terminal caller
    receiver beginOk atStart nextOk followingOk afterNext byLast ready headOk

/-- From the restart through the limit, up-to-date honest heads descend from the observed root.

Otherwise two honest stores collide, or the a priori evidence from the anchor holds.

That is the bound with twice the anchor's drift, or hash evidence.

It says nothing where the guard of the drift fails at the epoch that the bound reads.

That epoch is the later of the horizon and the epoch before the anchor's. -/
theorem Execution.observedRestart_covers_or_apriori
    {Δ limit : ℕ} {anchor : Store preset} {horizon : Epoch} {g : ForkedBeaconState preset}
    -- The anchor state is reached by a run from genesis.
    (pre : Run config checks g ⟨fork, anchorState⟩) (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the anchor's registry leaves room through the horizon.
    --
    -- Assume also that from Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- From PQ, assume that no two keys of the run to the anchor derive one legacy key.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to the anchor fits that delay.
    (backlog : .pq ≤ fork → pre.ConsolidationBacklogsBounded)
    (sync : e.Synchronous Δ)
    (admitted : BlocksAdmitted e 0 Δ limit) (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores start from the anchor, whose block and state share a slot that starts an epoch.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through the limit, honest stores hold nonzero state roots and lack the anchor's parent.
    --
    -- They read epochs within the horizon, hold states before the next fork and meet both floors.
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- Each justified checkpoint past the anchor's has a vote signed by an honest validator.
    (signedAll : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    -- The caller calls at the start of each slot from a first slot after the anchor's epoch.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    (anchorBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ (e.world n).time = begin.toNat)
    -- At the selected call by the limit, the caller replaces its base with the observed block.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    (nBound : (e.world n).time ≤ limit) {head base : Root} {slot : Slot}
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    (replaces : ((e.world n).state u).ReplacesBase config after head base slot) :
    HonestHeadsCover (e := e) after.currentEpochObservedJustifiedCheckpoint.root (e.world n).time
      (limit + 1) ∨
    HonestCollision (e := e) limit ∨ AnchorAprioriEvidence (e := e) pre horizon limit := by
  have long : 1 < preset.SLOTS_PER_EPOCH := UInt64.lt_iff_toNat_lt.mpr (by simp; omega)
  rcases e.observedRestart_covers_or_evidence pre
      (pre.not_legacyKeyCollision_of_pq_le keys) genesis
      parameters sync admitted fits anchored start anchorSlot anchorBoundary
      slots long roots absent bounded heldEarly enough terminal
      signedAll caller anchorBefore atSlots calls nBound slotOk replaces with
    cover | collision | direct | justified
  · exact .inl cover
  · exact .inr (.inl collision)
  · exact .inr (.inr (direct.apriori anchored start anchorSlot slots bounded genesis parameters
      caps aligned twoSlots room small keys delays backlog))
  · exact .inr (.inr (justified.apriori anchored start anchorSlot slots bounded genesis
      parameters caps aligned twoSlots room small keys delays backlog))

/-- The heads descend from the observed root, or evidence holds, with genesis room from Gloas.

The run from genesis to the anchor carries that room to the anchor. -/
theorem Execution.observedRestart_covers_or_apriori_of_genesisRoom
    {Δ limit : ℕ} {anchor : Store preset} {horizon : Epoch} {g : ForkedBeaconState preset}
    -- The anchor state is reached by a run from genesis.
    (pre : Run config checks g ⟨fork, anchorState⟩) (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the registry of genesis leaves room through the horizon.
    --
    -- Assume also that from Gloas the registry limit is at most `2^40`, as on mainnet and minimal.
    (genesisRoom : .glamsterdam ≤ fork → GenesisRegistryRoom preset g.state horizon.toNat)
    (small : .glamsterdam ≤ fork → preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- From PQ, assume that no two keys of the run to the anchor derive one legacy key.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to the anchor fits that delay.
    (backlog : .pq ≤ fork → pre.ConsolidationBacklogsBounded)
    (sync : e.Synchronous Δ)
    (admitted : BlocksAdmitted e 0 Δ limit) (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores start from the anchor, whose block and state share a slot that starts an epoch.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through the limit, honest stores hold nonzero state roots and lack the anchor's parent.
    --
    -- They read epochs within the horizon, hold states before the next fork and meet both floors.
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- Each justified checkpoint past the anchor's has a vote signed by an honest validator.
    (signedAll : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    -- The caller calls at the start of each slot from a first slot after the anchor's epoch.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    (anchorBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ (e.world n).time = begin.toNat)
    -- At the selected call by the limit, the caller replaces its base with the observed block.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    (nBound : (e.world n).time ≤ limit) {head base : Root} {slot : Slot}
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    (replaces : ((e.world n).state u).ReplacesBase config after head base slot) :
    HonestHeadsCover (e := e) after.currentEpochObservedJustifiedCheckpoint.root (e.world n).time
      (limit + 1) ∨
    HonestCollision (e := e) limit ∨ AnchorAprioriEvidence (e := e) pre horizon limit :=
  e.observedRestart_covers_or_apriori
    (room := fun gloas => anchorRegistryRoom_of_run pre (by omega)
      (UInt64.le_iff_toNat_le.mp
        (e.anchor_epoch_le_horizon anchored start anchorSlot slots bounded caller nBound))
      (genesisRoom gloas))
    pre genesis parameters caps aligned twoSlots small keys delays backlog sync admitted fits
    anchored start anchorSlot anchorBoundary slots roots absent bounded heldEarly enough terminal
    signedAll caller anchorBefore atSlots calls nBound slotOk replaces

end EthLib.Consensus.Models.Network
