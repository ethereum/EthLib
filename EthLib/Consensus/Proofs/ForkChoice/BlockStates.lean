module

public import EthLib.Consensus.Proofs.ForkChoice.ForwardClock
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Transition.Execution
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Proofs: each block state of a store comes from the state of its parent

A reachable store keeps a state for each known block.

Along a chain of known blocks above the anchor, each state is the transition of the one before.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

namespace Store

/-- Each known block of a store has a state, the state after that block.

Some checks accept every signature, so this says nothing on signatures. -/
def BlockStatesFromParents (config : Config) (allowed : SignatureChecks → Prop)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork)
    (store : Store preset fork) : Prop :=
  ∀ ⦃root : Root⦄ ⦃block : BeaconBlock preset fork⦄, store.blocks[root]? = some block →
    ∃ state, store.blockStates[root]? = some state ∧
      -- A known anchor block has the anchor state.
      --
      -- That case reads the block, not its root.
      --
      -- A reachable store keeps each block at its own root.
      (block = anchorBlock → state = anchorState) ∧
      -- Any other block is the message of a signed block whose transition gives that state.
      --
      -- The transition ran with some execution engine, which may differ between blocks.
      (block ≠ anchorBlock → ∃ parentState checks engine, ∃ signed : SignedBeaconBlock preset fork,
        -- It ran with a setting of the signature checks that the given predicate allows.
        allowed checks ∧ signed.message = block ∧
        -- The transition starts from the state of the parent, which the store keeps.
        store.blockStates[block.parentRoot]? = some parentState ∧
        -- It checks the state root, and the signature of the proposer under those checks.
        stateTransition config checks engine parentState signed true = .ok state)

end Store

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}

/-- A reachable store knows the anchor block, at its own root. -/
theorem Store.Reachable.anchor_known
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    ∃ root, SszType.hashTreeRoot anchorBlock = .ok root ∧
      store.blocks[root]? = some anchorBlock := by
  refine (Store.ReachableRules.of_maps (P := fun s : Store preset fork => ∃ root,
    SszType.hashTreeRoot anchorBlock = .ok root ∧ s.blocks[root]? = some anchorBlock) ?_ ?_
    fun ⟨r, h, f⟩ blocks _ => ⟨r, h, blocks ▸ f⟩).reachable reachable
  · intro _ made
    obtain ⟨anchorRoot, hashed, blocks, -⟩ := getForkchoiceStore_maps made
    exact ⟨anchorRoot, hashed, by rw [blocks, getElem?_insert_root]; simp⟩
  · exact fun _ _ ⟨r, h, f⟩ added => ⟨r, h, onBlock_blocks_of_found added f⟩

/-- A handler that keeps the blocks and the block states keeps the states from the parents. -/
private theorem Store.BlockStatesFromParents.of_maps {allowed : SignatureChecks → Prop}
    {after : Store preset fork} (blocks : after.blocks = store.blocks)
    (states : after.blockStates = store.blockStates)
    (holds : store.BlockStatesFromParents config allowed anchorState anchorBlock) :
    after.BlockStatesFromParents config allowed anchorState anchorBlock := by
  intro root block found
  rw [blocks] at found
  rw [states]
  exact holds found

/-- The store built from the anchor has each state from its parent. -/
private theorem Store.BlockStatesFromParents.anchor {allowed : SignatureChecks → Prop}
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    store.BlockStatesFromParents config allowed anchorState anchorBlock := by
  obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
  intro root block found
  rw [blocks, getElem?_insert_root] at found
  rw [states, getElem?_insert_root]
  by_cases same : anchorRoot = root
  · simp only [same, ↓reduceIte, Option.some.injEq] at found
    simp only [same, ↓reduceIte]
    subst found
    exact ⟨_, rfl, fun _ => rfl, fun ne => absurd rfl ne⟩
  · simp [same] at found

/-- A block handled with an allowed setting of the checks keeps the states from the parents. -/
private theorem Store.BlockStatesFromParents.onBlock {allowed : SignatureChecks → Prop}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {prior after : Store preset fork}
    (ok : allowed checks) (previous : Store.Reachable config anchorState anchorBlock prior)
    (ih : prior.BlockStatesFromParents config allowed anchorState anchorBlock)
    (added : prior.onBlock config checks sources signed = .ok after) :
    after.BlockStatesFromParents config allowed anchorState anchorBlock := by
  rcases Store.onBlock_same_or_insert added with
    same | ⟨blockRoot, hashed, fresh, blocks, pre, state, preFound, transition, states⟩
  · subst same
    exact ih
  have parentNe : ∀ {parentState : BeaconState preset fork} {parentRoot : Root},
      prior.blockStates[parentRoot]? = some parentState → blockRoot ≠ parentRoot := by
    rintro _ _ hasState rfl
    have none := previous.blockState_eq_none fresh
    rw [none] at hasState
    cases hasState
  intro root block found
  rw [blocks, getElem?_insert_root] at found
  rw [states, getElem?_insert_root]
  by_cases same : blockRoot = root
  · simp only [same, ↓reduceIte, Option.some.injEq] at found
    subst found
    simp only [same, ↓reduceIte]
    have notAnchor : signed.message ≠ anchorBlock := by
      intro eq
      obtain ⟨r, h, f⟩ := previous.anchor_known
      rw [← eq, hashed] at h
      cases h
      rw [fresh] at f
      cases f
    refine ⟨state, rfl, fun eq => absurd eq notAnchor,
      fun _ => ⟨pre, _, _, _, ok, rfl, ?_, transition⟩⟩
    rw [getElem?_insert_root]
    simp only [← same, parentNe preFound, ↓reduceIte]
    exact preFound
  · simp only [same, ↓reduceIte] at found ⊢
    obtain ⟨old, oldFound, rest⟩ := ih found
    refine ⟨old, oldFound, rest.1, fun ne => ?_⟩
    obtain ⟨p, c, e, s, hc, hs, hp, ht⟩ := rest.2 ne
    refine ⟨p, c, e, s, hc, hs, ?_, ht⟩
    rw [getElem?_insert_root]
    simp only [parentNe hp, ↓reduceIte]
    exact hp

/-- The rules that keep the states from the parents, for blocks under allowed checks. -/
theorem Store.BlockStatesFromParents.rules (allowed : SignatureChecks → Prop) :
    Store.ReachableRules config allowed anchorState anchorBlock
      (·.BlockStatesFromParents config allowed anchorState anchorBlock) :=
  .of_maps .anchor (fun ok previous ih added => .onBlock ok previous ih added)
    fun holds blocks states => .of_maps blocks states holds

/-- In a reachable store, each known block has the state after it, from the state of its parent.

A known anchor block has the anchor state instead.

The transitions may run with any setting of the signature checks. -/
theorem Store.Reachable.blockStatesFromParents
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    store.BlockStatesFromParents config (fun _ => True) anchorState anchorBlock :=
  (Store.BlockStatesFromParents.rules _).reachable reachable

/-- A property that holds at the anchor state and follows the blocks holds at each held state. -/
theorem Store.Reachable.blockState_induction {allowed : SignatureChecks → Prop}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Each known block has a state: the anchor state, or a transition with allowed checks.
    (imported : store.BlockStatesFromParents config allowed anchorState anchorBlock)
    -- The property relates a root and a state.
    (P : Root → BeaconState preset fork → Prop)
    -- It holds at the anchor state, for each root of the anchor block.
    (anchor : ∀ ⦃root : Root⦄, store.blocks[root]? = some anchorBlock → P root anchorState)
    -- It passes from a parent's state to its block's, by a transition run with allowed checks.
    (step : ∀ ⦃root : Root⦄ ⦃block : BeaconBlock preset fork⦄
      ⦃parentState state : BeaconState preset fork⦄ ⦃checks : SignatureChecks⦄
      ⦃engine : ExecutionEngine preset fork⦄ ⦃signed : SignedBeaconBlock preset fork⦄,
      store.blocks[root]? = some block → store.blockStates[root]? = some state →
      block ≠ anchorBlock → allowed checks → signed.message = block →
      store.blockStates[block.parentRoot]? = some parentState →
      stateTransition config checks engine parentState signed true = .ok state →
      P block.parentRoot parentState → P root state)
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` at `root`.
    (held : store.blockStates[root]? = some state) :
    -- The property holds there.
    P root state := by
  induction hslot : state.slot.toNat using Nat.strong_induction_on generalizing root state with
  | _ n ih =>
  obtain ⟨block, found⟩ := reachable.known_of_blockState held
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := imported found
  rw [held, Option.some.injEq] at keptFound
  subst keptFound
  by_cases same : block = anchorBlock
  · rw [isAnchor same]
    exact anchor (same ▸ found)
  · obtain ⟨parentState, checks, engine, signed, ok, message, parentHeld, transitioned⟩ :=
      notAnchor same
    -- The parent state is at an earlier slot, so the property already holds there.
    have bounds := stateTransition_slot transitioned
    exact step found held same ok message parentHeld transitioned
      (ih _ (hslot ▸ bounds.2 ▸ UInt64.lt_iff_toNat_lt.mp bounds.1) parentHeld rfl)

/-- In a reachable store, a known block is at or before the slot of its state.

The anchor block must not be after the anchor state. -/
theorem Store.Reachable.slot_le_of_blockState
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    (found : store.blocks[root]? = some block)
    (stateFound : store.blockStates[root]? = some state) : block.slot ≤ state.slot := by
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents found
  rw [stateFound, Option.some.injEq] at keptFound
  subst keptFound
  by_cases same : block = anchorBlock
  · rw [isAnchor same, same]
    exact anchorSlot
  · obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor same
    rw [(stateTransition_slot transition).2, message]
    exact UInt64.le_refl _

/-- In a reachable store, a known block's state is at the block's slot.

The anchor block must be at the anchor state's slot, since its state is the anchor state. -/
theorem Store.Reachable.blockState_slot_eq
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot = anchorState.slot) {root : Root}
    {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    (found : store.blocks[root]? = some block)
    (stateFound : store.blockStates[root]? = some state) : state.slot = block.slot := by
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents found
  rw [stateFound, Option.some.injEq] at keptFound
  subst keptFound
  by_cases same : block = anchorBlock
  · rw [isAnchor same, same, anchorSlot]
  · obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor same
    rw [(stateTransition_slot transition).2, message]

/-- In a store built with one setting of the checks, each block state comes from its parent.

Each transition runs with that setting.

A known anchor block has the anchor state instead. -/
theorem Store.ForwardReachableWith.blockStatesFromParents {checks : SignatureChecks}
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store) :
    store.BlockStatesFromParents config (· = checks) anchorState anchorBlock :=
  (Store.BlockStatesFromParents.rules _).forwardReachableWith reached

/-- A handler that changes neither the block states nor the clock keeps their slot bound. -/
private theorem blockStates_le_of_same {after : Store preset fork}
    (states : after.blockStates = store.blockStates) (clock : Store.SameClock store after)
    (holds : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
        ∃ current, store.getCurrentSlot config = .ok current ∧ state.slot ≤ current) :
    ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄, after.blockStates[root]? = some state →
      ∃ current, after.getCurrentSlot config = .ok current ∧ state.slot ≤ current := by
  intro root state found
  rw [states] at found
  rw [clock.getCurrentSlot]
  exact holds found

/-- In a store with a forward clock, each block state is at or before the current slot. -/
theorem Store.ForwardReachable.slot_le_of_blockState_of_getCurrentSlot
    (forward : Store.ForwardReachable config anchorState anchorBlock store) {root : Root}
    {state : BeaconState preset fork} {current : Slot}
    (stateFound : store.blockStates[root]? = some state)
    (slotOk : store.getCurrentSlot config = .ok current) : state.slot ≤ current := by
  suffices holds : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
        ∃ current, store.getCurrentSlot config = .ok current ∧ state.slot ≤ current by
    obtain ⟨other, otherOk, le⟩ := holds stateFound
    rw [slotOk, Except.ok.injEq] at otherOk
    exact otherOk ▸ le
  have positive := Store.slotDuration_pos slotOk
  clear stateFound slotOk
  induction forward with
  | anchor made =>
    -- The only block state is the anchor state, at the current slot.
    intro root state found
    obtain ⟨anchorRoot, -, -, states⟩ := getForkchoiceStore_maps made
    rw [states, getElem?_insert_root] at found
    split at found
    · rw [Option.some.injEq] at found
      subst found
      exact ⟨_, getCurrentSlot_getForkchoiceStore positive made, UInt64.le_refl _⟩
    · simp at found
  | tick previous forward ticked ih =>
    intro root state found
    obtain ⟨-, -, -, states⟩ := Store.onTick_frame ticked
    rw [states] at found
    obtain ⟨current, slotOk, le⟩ := ih found
    -- The clock of an honest node only moves forward.
    obtain ⟨later, laterOk, laterLe⟩ := Store.exists_getCurrentSlot_onTick_ge forward ticked slotOk
    exact ⟨later, laterOk, UInt64.le_trans le laterLe⟩
  | block _ added ih =>
    -- A block from the future is refused, and the state of a new block is at its slot.
    rcases Store.onBlock_same_or_insert added with
      same | ⟨blockRoot, hashed, fresh, -, pre, newState, -, transition, states⟩
    · subst same
      exact ih
    intro root state found
    rw [(Store.onBlock_sameClock added).getCurrentSlot]
    rw [states, getElem?_insert_root] at found
    split at found
    · rw [Option.some.injEq] at found
      subst found
      obtain ⟨current, slotOk, le⟩ := (Store.onBlock_checks hashed
        (by simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]) added).1
      exact ⟨current, slotOk, (stateTransition_slot transition).2 ▸ le⟩
    · exact ih found
  | attestation _ attested ih =>
    exact blockStates_le_of_same (Store.onAttestation_frame attested).2.2.1
      (Store.onAttestation_sameClock attested) ih
  | attesterSlashing _ slashed ih =>
    exact blockStates_le_of_same (Store.onAttesterSlashing_frame slashed).2.2.1
      (Store.onAttesterSlashing_sameClock slashed) ih
  | payloadAttestation _ voted ih =>
    exact blockStates_le_of_same (onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2
      (Store.onPayloadAttestationMessage_sameClock voted) ih
  | envelope _ accepted ih =>
    exact blockStates_le_of_same (Store.onExecutionPayloadEnvelope_frame accepted).2.2
      (Store.onExecutionPayloadEnvelope_sameClock accepted) ih

/-- A forward store has a current slot no earlier than any held block or block state. -/
theorem Store.ForwardReachable.slots_le_current
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- A slot lasts a positive time.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) :
    -- The store has a current slot `current`.
    ∃ current, store.getCurrentSlot config = .ok current ∧
      -- Each known block is at or before `current`.
      (∀ (root : Root) (block : BeaconBlock preset fork),
        store.blocks[root]? = some block → block.slot ≤ current) ∧
      -- Each held block state is at or before `current`.
      (∀ (root : Root) (state : BeaconState preset fork),
        store.blockStates[root]? = some state → state.slot ≤ current) := by
  obtain ⟨current, slotOk⟩ := forward.exists_getCurrentSlot positive
  have states := fun root state found =>
    forward.slot_le_of_blockState_of_getCurrentSlot (root := root) (state := state) found slotOk
  refine ⟨current, slotOk, ?_, states⟩
  intro root block found
  obtain ⟨state, stateFound, -⟩ := forward.reachable.blockStatesFromParents found
  exact UInt64.le_trans
    (forward.reachable.slot_le_of_blockState anchorSlot found stateFound)
    (states root state stateFound)

/-- A held block of a forward store is in the epoch of the store's slot or before. -/
theorem Store.ForwardReachable.block_epoch_le_current
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {slot : Slot} (slotOk : store.getCurrentSlot config = .ok slot) {root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    (computeEpochAtSlot preset block.slot).toNat ≤ (computeEpochAtSlot preset slot).toNat := by
  obtain ⟨current, currentOk, blocksLe, -⟩ := forward.slots_le_current slots anchorSlot
  obtain rfl : current = slot := Except.ok.inj (currentOk.symm.trans slotOk)
  exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp (blocksLe root block found))

/-- The anchor state hashes to the state root of its anchor block. -/
theorem Store.Reachable.anchorState_root
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    SszType.hashTreeRoot anchorState = .ok anchorBlock.stateRoot := by
  induction reachable with
  | anchor made =>
    obtain ⟨_, _, hashed, -⟩ := reads_of_getForkchoiceStore made
    exact hashed
  | _ => assumption

/-- A non-anchor block state has the block's slot and header with an empty state root. -/
theorem Store.Reachable.blockState_header
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock) :
    -- The state is at the slot of the block.
    state.slot = block.slot ∧
      -- The state hashes to the state root of the block.
      SszType.hashTreeRoot state = .ok block.stateRoot ∧
      -- The body of the block hashes to some root `bodyRoot`.
      ∃ bodyRoot, SszType.hashTreeRoot block.body = .ok bodyRoot ∧
        -- The latest header is that of the block, with `bodyRoot` and a zero state root.
        state.latestBlockHeader =
          { slot := block.slot, proposerIndex := block.proposerIndex,
            parentRoot := block.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot } := by
  obtain ⟨post, postOk, -, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  obtain ⟨parent, checks, engine, signed, -, message, -, transitioned⟩ := produced other
  obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
  refine ⟨by simpa [message] using (stateTransition_slot transitioned).2, ?_, ?_⟩
  · simpa [message] using run.block.rootOk rfl
  · simpa [message] using latestBlockHeader_processBlock run.block.processedOk

/-- From Capella to Fulu, a transition writes the hash of its payload in the latest header.

The parent hash of that payload is the hash in the latest header of the state before. -/
theorem stateTransition_payloadHashes
    -- The fork is Capella or later, and before Gloas.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {pre state : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validate : Bool}
    -- The transition takes the block from the state `pre` to the state `state`.
    (transitioned : stateTransition config checks engine pre signed validate = .ok state) :
    -- The latest header holds the block hash of the payload.
    (state.latestExecutionPayloadHeader range).blockHash =
        (signed.message.body.executionPayload range).blockHash ∧
      -- The payload extends the latest payload of the state before.
      (signed.message.body.executionPayload range).parentHash =
        (pre.latestExecutionPayloadHeader range).blockHash := by
  obtain ⟨transition, rfl⟩ := stateTransition_steps transitioned
  obtain ⟨run, result⟩ := processBlock_ok transition.block.processedOk
  obtain ⟨execution, -, revealed⟩ := run.exists_execution range.1
  have paid := execution.payloadOk range (.inl capella)
  constructor
  · -- The reveal, vote, operations and sync aggregate keep the header the payload wrote.
    have rest := (payloadInputs_processEth1Data
      (run.input.votedOk (Nat.lt_trans range.2 (by decide)))).trans <|
      (payloadInputs_processOperations run.operatedOk).trans <|
        run.syncedStep_of PayloadInputs PayloadInputs.refl fun _ ok =>
          payloadInputsLaws.processSyncAggregate ok
    have kept := rest.latestExecutionPayloadHeader.trans
      (payloadInputs_processRandao revealed).latestExecutionPayloadHeader
    rw [StateTransitionRun.result, ApplySignedBlockRun.result, result, kept]
    exact processExecutionPayload_blockHash paid
  · -- The payload check reads the header left by the parent, even after missed slots.
    have headed := run.input.headedOk
    rw [run.input.parentedBefore range.2] at headed
    have withdrawn := payloadInputs_processWithdrawals (execution.withdrawnOk capella)
    have kept := withdrawn.latestExecutionPayloadHeader.trans
      (payloadInputs_processBlockHeader headed).latestExecutionPayloadHeader
    rw [processExecutionPayload_parentHash paid (.inl capella), kept,
      processSlots_latestExecutionPayloadHeader transition.advancedOk]

/-- From Capella to Fulu, the payload links the latest execution hashes of two block states. -/
theorem Store.Reachable.blockState_payloadHashes
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The fork is Capella or later, and before Gloas.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block.
    (found : store.blocks[root]? = some block)
    -- It also holds the state of that block.
    (stored : store.blockStates[root]? = some state)
    -- The block is not the anchor.
    (other : block ≠ anchorBlock) :
    -- The latest header holds the block hash of the payload.
    (state.latestExecutionPayloadHeader range).blockHash =
        (block.body.executionPayload range).blockHash ∧
      -- The store holds the parent state.
      ∃ parent, store.blockStates[block.parentRoot]? = some parent ∧
        -- The payload extends the latest payload of that state.
        (block.body.executionPayload range).parentHash =
          (parent.latestExecutionPayloadHeader range).blockHash := by
  obtain ⟨post, postOk, -, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  obtain ⟨parent, checks, engine, signed, -, rfl, held, transitioned⟩ := produced other
  have hashes := stateTransition_payloadHashes capella (range := range) transitioned
  exact ⟨hashes.1, parent, held, hashes.2⟩

/-- From Gloas, a non-anchor block state holds the bid of its block as the latest bid. -/
theorem Store.Reachable.blockState_latestBid
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- The latest bid of the state is the bid that the block carries.
    state.latestExecutionPayloadBid gloas =
      (block.body.signedExecutionPayloadBid gloas).message := by
  obtain ⟨post, postOk, -, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  obtain ⟨parent, checks, engine, signed, -, message, -, transitioned⟩ := produced other
  obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
  have processed := run.block.processedOk
  rw [message] at processed
  exact latestExecutionPayloadBid_processBlock gloas processed

/-- From Gloas, a non-anchor block state holds the parent hash of the bid of its block. -/
theorem Store.Reachable.blockState_latestBlockHash
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- The latest block hash of the state is the payload that the bid of the block builds on.
    state.latestBlockHash gloas =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  have bid := reachable.blockState_latestBid found stored other gloas
  obtain ⟨post, postOk, -, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  obtain ⟨parent, checks, engine, signed, -, message, -, transitioned⟩ := produced other
  obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
  rw [latestBlockHash_processBlock gloas run.block.processedOk, bid]

/-- From Gloas, the state holds both hashes of the bid of the block.

The block transition gives this; the store checks only the state root of the anchor. -/
structure BidHashesMatch (gloas : .glamsterdam ≤ fork) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) : Prop where
  -- The latest bid of the state names the block hash of the bid of the block.
  blockHash : (state.latestExecutionPayloadBid gloas).blockHash =
    (block.body.signedExecutionPayloadBid gloas).message.blockHash
  -- It also names the parent hash of that bid.
  parentHash : (state.latestExecutionPayloadBid gloas).parentBlockHash =
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash
  -- The latest block hash of the state is that parent hash.
  latestBlockHash : state.latestBlockHash gloas =
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash

/-- From Gloas, each held block state has the hashes of the bid of its block.

At the anchor block, it assumes them of the anchor state. -/
theorem Store.Reachable.bidHashesMatch_of_blockState
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {root : Root}
    {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block and its state.
    (found : store.blocks[root]? = some block) (stored : store.blockStates[root]? = some state)
    -- If this is the anchor block, the anchor state has the hashes of its bid.
    (aligned : block ≠ anchorBlock ∨ BidHashesMatch gloas anchorState anchorBlock) :
    -- The stored state has the hashes of the block's bid.
    BidHashesMatch gloas state block := by
  by_cases same : block = anchorBlock
  · -- The store keeps the original anchor state at this block.
    obtain ⟨_, kept, anchored, -⟩ := reachable.blockStatesFromParents found
    rw [stored, Option.some.injEq] at kept
    rw [kept, anchored same, same]
    exact aligned.resolve_left (not_not.mpr same)
  have bid := reachable.blockState_latestBid found stored same gloas
  exact ⟨congrArg (·.blockHash) bid, congrArg (·.parentBlockHash) bid,
    reachable.blockState_latestBlockHash found stored same gloas⟩

/-- Every held block state hashes to the state root of its block, including the anchor. -/
theorem Store.Reachable.blockState_root
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    (found : store.blocks[root]? = some block) (stored : store.blockStates[root]? = some state) :
    SszType.hashTreeRoot state = .ok block.stateRoot := by
  by_cases same : block = anchorBlock
  · obtain ⟨post, postOk, anchored, -⟩ := reachable.blockStatesFromParents found
    rw [stored, Option.some.injEq] at postOk
    subst post
    rw [anchored same, same]
    exact reachable.anchorState_root
  · exact (reachable.blockState_header found stored same).2.1

/-- The state kept for a known block sits at its slot, with its header but for the state root. -/
theorem Store.Reachable.blockState_latestBlockHeader
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest header of the anchor state matches the anchor block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state) :
    -- The state is at the slot of the block.
    state.slot = block.slot ∧
      -- The latest header has the slot of the block.
      state.latestBlockHeader.slot = block.slot ∧
      -- It has the proposer of the block.
      state.latestBlockHeader.proposerIndex = block.proposerIndex ∧
      -- It has the parent root of the block.
      state.latestBlockHeader.parentRoot = block.parentRoot ∧
      -- Its body root is the root of the body of the block.
      SszType.hashTreeRoot block.body = .ok state.latestBlockHeader.bodyRoot := by
  by_cases same : block = anchorBlock
  · obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents found
    rw [stored, Option.some.injEq] at keptFound
    subst keptFound
    rw [isAnchor same, same]
    exact ⟨anchorSlot.symm, anchorHeader⟩
  · obtain ⟨atSlot, -, bodyRoot, bodyRooted, header⟩ :=
      reachable.blockState_header found stored same
    rw [header]
    exact ⟨atSlot, rfl, rfl, rfl, bodyRooted⟩

/-- A root read after slot steps at a slot before the start is read in the start state. -/
private theorem getBlockRootAtSlot_of_processSlots {checks : SignatureChecks}
    {state advanced : BeaconState preset fork} {slot query : Slot} {readRoot : Root}
    (computed : processSlots config checks state slot = .ok advanced)
    (read : getBlockRootAtSlot advanced query = .ok readRoot) (old : query < state.slot) :
    getBlockRootAtSlot state query = .ok readRoot := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, -, advancedOk⟩ := computed
  exact getBlockRootAtSlot_of_advanceSlots advancedOk read old

/-- A history read after the anchor state agrees with the store's ancestor walk. -/
theorem Store.Reachable.blockState_history_ancestor
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Every known block has a nonzero state root.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      block.stateRoot ≠ Vector.replicate 32 0)
    {root readRoot : Root} {state : BeaconState preset fork} {query : Slot}
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state)
    -- The history of `state` gives `readRoot` at slot `query`.
    (read : getBlockRootAtSlot state query = .ok readRoot)
    -- The slot `query` is at or after the slot of the anchor state.
    (later : anchorState.slot ≤ query)
    -- The walk may start with any payload status.
    (status : PayloadStatus) :
    -- The ancestor walk from `root` to slot `query` ends at `readRoot`.
    (·.root) <$> store.getAncestor { root, payloadStatus := status } query = .ok readRoot := by
  obtain ⟨block, found⟩ := reachable.known_of_blockState stored
  obtain ⟨post, postOk, anchored, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  by_cases same : block = anchorBlock
  · rw [anchored same] at read
    have before := (getBlockRootAtSlot_ok_iff.mp read).1
    have le := UInt64.le_iff_toNat_le.mp later
    omega
  · obtain ⟨parent, checks, engine, signed, -, message, parentFound, transitioned⟩ := produced same
    obtain ⟨steps, done⟩ := stateTransition_steps transitioned
    have atSlot := (reachable.blockState_header found stored same).1
    have advancedRead : getBlockRootAtSlot steps.advanced query = .ok readRoot := by
      rw [done] at read
      unfold getBlockRootAtSlot at read ⊢
      obtain ⟨_, _, first, operated, last⟩ := processBlock_split steps.block.processedOk
      obtain ⟨_, _, before, attested, tail⟩ := processOperations_split operated
      have kept := foldlM_ok_invariant
        (fun s => s.blockRoots = steps.advanced.blockRoots)
        (fun s a t old ok => (payloadInputs_processAttestation ok).blockRoots.trans old)
        (before.blockRoots.trans first.blockRoots) attested
      rwa [processBlock_slot steps.block.processedOk,
        last.blockRoots.trans (tail.blockRoots.trans kept)] at read
    obtain ⟨parentBlock, parentKnown⟩ := reachable.known_of_blockState parentFound
    have parentLe :=
      Store.Reachable.slot_le_of_blockState anchorSlot reachable parentKnown parentFound
    have parentLt : parent.slot < block.slot := by
      simpa only [message] using (stateTransition_slot transitioned).1
    have above : ¬ block.slot ≤ query := by
      have before := (getBlockRootAtSlot_ok_iff.mp read).1
      rw [atSlot] at before
      exact UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr before)
    rw [Store.getAncestor_step found above parentKnown (UInt64.lt_of_le_of_lt parentLe parentLt)]
    by_cases old : query < parent.slot
    · exact reachable.blockState_history_ancestor anchorSlot nonzero parentFound
        (getBlockRootAtSlot_of_processSlots steps.advancedOk advancedRead old) later _
    · have cached := getBlockRootAtSlot_processSlots_header
        (reachable.blockState_root parentKnown parentFound) (nonzero _ _ parentKnown)
        steps.advancedOk advancedRead (UInt64.not_lt.mp old)
      have parentHash := (processBlock_parentRoot steps.block.processedOk).2.2
      rw [message] at parentHash
      have eq := Except.ok.inj (cached.symm.trans parentHash)
      rw [Store.getAncestor_of_le parentKnown (UInt64.le_trans parentLe (UInt64.not_lt.mp old))]
      simp only [Functor.map, Except.map, eq]
termination_by state.slot.toNat
decreasing_by
  have bounds := stateTransition_slot transitioned
  rw [bounds.2]
  exact UInt64.lt_iff_toNat_lt.mp bounds.1

/-- A later non-anchor block validates the anchor header after empty-slot processing. -/
private theorem Store.Reachable.anchor_processSlots_header
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    {root : Root} {block : BeaconBlock preset fork} {state advanced : BeaconState preset fork}
    {checks : SignatureChecks} {slot : Slot}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock)
    -- Slot processing advances the anchor state to `slot`, giving `advanced`.
    (computed : processSlots config checks anchorState slot = .ok advanced) :
    -- The latest header of `advanced` hashes to the root of the anchor block.
    SszType.hashTreeRoot advanced.latestBlockHeader = SszType.hashTreeRoot anchorBlock := by
  obtain ⟨post, postOk, -, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  obtain ⟨parent, childChecks, engine, signed, -, message, parentFound, transitioned⟩ :=
    produced other
  obtain ⟨parentBlock, parentKnown⟩ := reachable.known_of_blockState parentFound
  by_cases same : parentBlock = anchorBlock
  · obtain ⟨parentState, parentOk, anchored, -⟩ := reachable.blockStatesFromParents parentKnown
    rw [parentFound, Option.some.injEq] at parentOk
    subst parentState
    have parentEq := anchored same
    rw [parentEq] at transitioned
    obtain ⟨run, -⟩ := stateTransition_steps transitioned
    rw [processSlots_latestBlockHeader_eq reachable.anchorState_root nonzero computed
      run.advancedOk]
    have parentHash := (processBlock_parentRoot run.block.processedOk).2.2
    rw [message] at parentHash
    exact parentHash.trans (by simpa only [same] using (reachable.root parentKnown).symm)
  · exact reachable.anchor_processSlots_header nonzero parentKnown parentFound same computed
termination_by state.slot.toNat
decreasing_by
  have bounds := stateTransition_slot transitioned
  rw [bounds.2]
  exact UInt64.lt_iff_toNat_lt.mp bounds.1

/-- A known history root read during anchor lookahead names the anchor block. -/
private theorem Store.Reachable.anchor_processSlots_root
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    {root readRoot : Root} {advanced : BeaconState preset fork}
    {readBlock : BeaconBlock preset fork}
    {checks : SignatureChecks} {slot query : Slot}
    -- The store knows the anchor block at `root`.
    (found : store.blocks[root]? = some anchorBlock)
    -- The store knows a block at `readRoot`.
    (known : store.blocks[readRoot]? = some readBlock)
    -- Slot processing advances the anchor state to `slot`, giving `advanced`.
    (computed : processSlots config checks anchorState slot = .ok advanced)
    -- The history of `advanced` gives `readRoot` at slot `query`.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- The slot `query` is at or after the slot of the anchor state.
    (later : anchorState.slot ≤ query) :
    -- The root read is that of the anchor block.
    readRoot = root := by
  by_cases same : readBlock = anchorBlock
  · have hashed := reachable.root known
    rw [same, reachable.root found, Except.ok.injEq] at hashed
    exact hashed.symm
  · obtain ⟨state, stored, -⟩ := reachable.blockStatesFromParents known
    have header := reachable.anchor_processSlots_header nonzero known stored same computed
    have cached := getBlockRootAtSlot_processSlots_header reachable.anchorState_root
      nonzero computed read later
    rw [header, reachable.root found, Except.ok.injEq] at cached
    exact cached.symm

/-- A history root in lookahead agrees with the ancestor walk from a block other than the anchor. -/
theorem Store.Reachable.lookahead_history_ancestor_of_ne_anchor
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block's slot is at most the anchor state's slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The held blocks have nonzero state roots.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      block.stateRoot ≠ Vector.replicate 32 0)
    {root readRoot : Root} {state advanced : BeaconState preset fork}
    {checks : SignatureChecks} {slot query : Slot}
    -- The store holds a state at `root`.
    (stored : store.blockStates[root]? = some state)
    -- The block at the root is not the anchor block.
    (notAnchor : ∀ block, store.blocks[root]? = some block → block ≠ anchorBlock)
    -- The lookahead state of that state at `slot` is `advanced`.
    (computed : lookaheadState config checks state slot = .ok advanced)
    -- The block root that `advanced` records at `query` is `readRoot`.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- The query is at or after the anchor state.
    (later : anchorState.slot ≤ query) (status : PayloadStatus) :
    -- The walk from the root to `query` reaches the read root.
    (·.root) <$> store.getAncestor { root, payloadStatus := status } query = .ok readRoot := by
  rcases lookaheadState_eq_ok_iff.mp computed with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  · by_cases old : query < state.slot
    · -- A read before the state's slot is a read of the state itself.
      exact reachable.blockState_history_ancestor anchorSlot nonzero stored
        (getBlockRootAtSlot_of_processSlots slotsOk read old) later status
    · -- A later read names the block itself, through the header filled by the empty slots.
      obtain ⟨block, found⟩ := reachable.known_of_blockState stored
      have same := notAnchor block found
      have eq := getBlockRootAtSlot_processSlots_header (reachable.blockState_root found stored)
        (nonzero _ _ found) slotsOk read (UInt64.not_lt.mp old)
      have filled := processSlots_latestBlockHeader_of_zero
        (by rw [(reachable.blockState_header found stored same).2.2.choose_spec.2])
        (reachable.blockState_root found stored) (nonzero _ _ found) slotsOk
      have body := (reachable.blockState_header found stored same).2.2.choose_spec
      have blockHash := (BeaconBlock.hashTreeRoot_header body.1).trans (reachable.root found)
      rw [filled, body.2, blockHash, Except.ok.injEq] at eq
      rw [Store.getAncestor_of_le found (UInt64.le_trans
        (Store.Reachable.slot_le_of_blockState anchorSlot reachable found stored)
        (UInt64.not_lt.mp old))]
      simp only [Functor.map, Except.map, eq]
  · exact reachable.blockState_history_ancestor anchorSlot nonzero stored read later status

/-- From an anchor with one balance per validator, each block state of a reachable store has one. -/
theorem Store.Reachable.blockState_balancesMatch
    -- The anchor state has one balance for each validator.
    (anchorMatched : BalancesMatch anchorState)
    -- The handlers built the store from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` for `root`.
    (found : store.blockStates[root]? = some state) :
    -- That state also has one balance for each validator.
    BalancesMatch state :=
  reachable.blockState_induction reachable.blockStatesFromParents
    (fun _ state => BalancesMatch state) (fun _ _ => anchorMatched)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ transition parentMatched =>
      stateTransition_balancesMatch parentMatched transition)
    found

/-- In a reachable store, each block state is at or after the anchor state. -/
theorem Store.Reachable.anchorSlot_le_of_blockState
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {state : BeaconState preset fork} (found : store.blockStates[root]? = some state) :
    anchorState.slot ≤ state.slot :=
  reachable.blockState_induction reachable.blockStatesFromParents
    (fun _ state => anchorState.slot ≤ state.slot) (fun _ _ => UInt64.le_refl _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ transition previous => by
      obtain ⟨lower, atBlock⟩ := stateTransition_slot transition
      exact UInt64.le_trans previous (UInt64.le_of_lt (atBlock ▸ lower)))
    found

/-- In a reachable store, each known block is at or after the anchor block.

The anchor block must not be after the anchor state. -/
theorem Store.Reachable.anchorSlot_le
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    anchorBlock.slot ≤ block.slot := by
  obtain ⟨_, -, -, notAnchor⟩ := reachable.blockStatesFromParents found
  by_cases same : block = anchorBlock
  · rw [same]
    exact UInt64.le_refl _
  · obtain ⟨parentState, checks, engine, signed, -, message, parentFound, transition⟩ :=
      notAnchor same
    obtain ⟨lower, -⟩ := stateTransition_slot transition
    rw [message] at lower
    exact UInt64.le_trans anchorSlot (UInt64.le_trans
      (reachable.anchorSlot_le_of_blockState parentFound) (UInt64.le_of_lt lower))

/-- In a reachable store, a known block other than the anchor block has a known parent below it.

This needs no condition on the parent root of the anchor block. -/
theorem Store.Reachable.parent_of_ne_anchor
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    -- The store knows `block` at `root`.
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    -- The block is not the anchor block.
    (notAnchor : block ≠ anchorBlock) :
    -- The store knows its parent, at a lower slot.
    ∃ parent, store.blocks[block.parentRoot]? = some parent ∧ parent.slot < block.slot := by
  obtain ⟨_, -, -, fromParent⟩ := reachable.blockStatesFromParents found
  obtain ⟨parentState, _, _, signed, -, message, parentStateFound, transition⟩ :=
    fromParent notAnchor
  obtain ⟨parent, parentFound⟩ := reachable.known_of_blockState parentStateFound
  have lower : parentState.slot < block.slot := message ▸ (stateTransition_slot transition).1
  exact ⟨parent, parentFound, UInt64.lt_of_le_of_lt
    (reachable.slot_le_of_blockState anchorSlot parentFound parentStateFound) lower⟩

/-- In a reachable store, a walk from a known block to the anchor slot or later succeeds. -/
theorem Store.Reachable.getAncestor_ok
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The store does not hold the parent of the anchor block.
    (absent : store.blocks[anchorBlock.parentRoot]? = none) {node : ForkChoiceNode}
    -- The store holds the block of the node.
    {block : BeaconBlock preset fork} (held : store.blocks[node.root]? = some block)
    -- The slot is at or after the anchor block.
    {slot : Slot} (above : anchorBlock.slot ≤ slot) :
    -- The walk from the node to the slot returns an ancestor.
    ∃ ancestor, store.getAncestor node slot = .ok ancestor := by
  obtain ⟨_, _, kept⟩ := reachable.anchor_known
  exact Store.getAncestor_ok_of_orphans_le (reachable.parentsBelow anchorSlot absent)
    (fun _ _ known orphan =>
      UInt64.le_trans (reachable.orphans_le anchorSlot known orphan kept) above) held

/-- One slot step starts the next epoch or keeps the justified and finalized checkpoints. -/
private theorem advanceSlot_checkpoints {checks : SignatureChecks}
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) :
    after.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
        state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 ∨
      after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
        after.finalizedCheckpoint = state.finalizedCheckpoint := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨boundary, -⟩ | ⟨-, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · exact .inl (nextSlot_epoch_of_boundary run.next_toNat boundary)
  · -- Without the epoch step, the step only caches the slot.
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    right
    rw [AdvanceSlotRun.result, same, cachedEq]
    exact ⟨rfl, rfl⟩

/-- Slot steps that stay in one epoch keep the current justified and the finalized checkpoint. -/
private theorem advanceSlots_checkpoints {checks : SignatureChecks} :
    ∀ {count : ℕ} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
      (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat =
        state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
      after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
        after.finalizedCheckpoint = state.finalizedCheckpoint
  | 0, state, after, computed, _ => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    simp [computed]
  | count + 1, state, after, computed, inside => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    have nextSlot := advanceSlot_slot nextOk
    -- The next slot lies between the two ends, so in the same epoch.
    have up : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        next.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
    have down : next.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        (state.slot.toNat + (count + 1)) / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by omega)
    have sum : next.slot.toNat + count = state.slot.toNat + (count + 1) := by omega
    rcases advanceSlot_checkpoints nextOk with crossed | kept
    · omega
    · have later := advanceSlots_checkpoints rest (by rw [sum]; omega)
      exact ⟨later.1.trans kept.1, later.2.trans kept.2⟩

/-- Processing slots inside one epoch keeps the justified and finalized checkpoints. -/
theorem processSlots_checkpoints {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slot : Slot}
    (computed : processSlots config checks state slot = .ok after)
    (sameEpoch : computeEpochAtSlot preset slot = computeEpochAtSlot preset state.slot) :
    after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
      after.finalizedCheckpoint = state.finalizedCheckpoint := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, lt, advanced⟩ := computed
  refine advanceSlots_checkpoints advanced ?_
  have epochs := congrArg UInt64.toNat sameEpoch
  simp only [computeEpochAtSlot, UInt64.toNat_div] at epochs
  have lt' := UInt64.lt_iff_toNat_lt.mp lt
  rw [Nat.add_sub_cancel' (by omega)]
  exact epochs

/-- Processing slots up to a slot in the same epoch keeps the current justified checkpoint. -/
theorem processSlots_currentJustified {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slot : Slot}
    (computed : processSlots config checks state slot = .ok after)
    (sameEpoch : computeEpochAtSlot preset slot = computeEpochAtSlot preset state.slot) :
    after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint :=
  (processSlots_checkpoints computed sameEpoch).1

/-- A block in the epoch of its parent state keeps the current justified checkpoint. -/
private theorem stateTransition_currentJustified {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after)
    (sameEpoch :
      computeEpochAtSlot preset signed.message.slot = computeEpochAtSlot preset state.slot) :
    after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  rw [(frame_processBlock run.block.processedOk).currentJustified]
  exact processSlots_currentJustified run.advancedOk sameEpoch

/-- A descendant of a block in one epoch keeps the current justified checkpoint of its state. -/
theorem Store.Reachable.currentJustified_of_isAncestor
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block's slot is at most the anchor state's slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {root tip : Root} {rootBlock tipBlock : BeaconBlock preset fork}
    {rootState tipState : BeaconState preset fork}
    -- The store holds the block `rootBlock` at `root`.
    (rootFound : store.blocks[root]? = some rootBlock)
    -- The store holds the block `tipBlock` at `tip`.
    (tipFound : store.blocks[tip]? = some tipBlock)
    -- The store holds the state `rootState` at `root`.
    (rootStored : store.blockStates[root]? = some rootState)
    -- The store holds the state `tipState` at `tip`.
    (tipStored : store.blockStates[tip]? = some tipState)
    -- The tip descends from the root.
    (descends : store.isAncestor { root := tip } { root } = .ok true)
    -- Both blocks lie in one epoch.
    (sameEpoch :
      computeEpochAtSlot preset tipBlock.slot = computeEpochAtSlot preset rootBlock.slot) :
    -- The tip's state has the current justified checkpoint of the root's state.
    tipState.currentJustifiedCheckpoint = rootState.currentJustifiedCheckpoint := by
  obtain ⟨reached, walk, rooted⟩ := Store.getAncestor_of_isAncestor rootFound descends
  -- The walk from the tip down to the root keeps the checkpoint at each step.
  suffices along : ∀ (node : ForkChoiceNode) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), store.getAncestor node rootBlock.slot = .ok reached →
      store.blocks[node.root]? = some block → store.blockStates[node.root]? = some state →
      computeEpochAtSlot preset block.slot = computeEpochAtSlot preset rootBlock.slot →
      state.currentJustifiedCheckpoint = rootState.currentJustifiedCheckpoint from
    along ⟨tip, .pending⟩ tipBlock tipState walk tipFound tipStored sameEpoch
  intro node block state nodeWalk found stored epoch
  clear walk
  induction nodeWalk using Store.getAncestor_ok_induction generalizing block state with
  | stop node _ _ _ =>
    -- The walk ends at the root itself.
    rw [rooted, rootStored, Option.some.injEq] at stored
    rw [stored]
  | step node ancestor block' parent found' above parentFound lower walk ih =>
    rw [found, Option.some.injEq] at found'
    subst found'
    -- The block is not the anchor block, which is below every other held block.
    have notAnchor : block ≠ anchorBlock := fun same =>
      UInt64.lt_irrefl _ (UInt64.lt_of_le_of_lt (reachable.anchorSlot_le anchorSlot parentFound)
        (same ▸ lower))
    obtain ⟨kept, keptStored, -, fromParent⟩ := reachable.blockStatesFromParents found
    rw [stored, Option.some.injEq] at keptStored
    subst kept
    obtain ⟨parentState, _, _, signed, -, message, parentStored, transition⟩ :=
      fromParent notAnchor
    -- The parent is at or above the root, so in its epoch.
    have parentAbove : rootBlock.slot ≤ parent.slot := by
      obtain ⟨parent', parentFound', stops | ⟨moves, -⟩⟩ := Store.getAncestor_ok_cases walk
      · rw [parentFound, Option.some.injEq] at parentFound'
        subst parent'
        rw [Store.getAncestor_of_le parentFound stops, Except.ok.injEq] at walk
        have parentRoot : block.parentRoot = root := by rw [← rooted, ← walk]
        rw [parentRoot, rootFound, Option.some.injEq] at parentFound
        rw [parentFound]
        exact UInt64.le_refl _
      · rw [parentFound, Option.some.injEq] at parentFound'
        exact UInt64.le_of_lt (UInt64.not_le.mp (parentFound' ▸ moves))
    have parentEpoch := epoch_eq_of_between parentAbove (UInt64.le_of_lt lower) epoch
    -- The parent state lies between the parent block and the block, so in the same epoch.
    have parentLe := Store.Reachable.slot_le_of_blockState anchorSlot reachable parentFound
      parentStored
    obtain ⟨stateLower, -⟩ := stateTransition_slot transition
    rw [message] at stateLower
    have stateEpoch := epoch_eq_of_between (UInt64.le_trans parentAbove parentLe)
      (UInt64.le_of_lt stateLower) epoch
    rw [stateTransition_currentJustified transition (by rw [message, stateEpoch, epoch]),
      ih rooted parent parentState parentFound parentStored parentEpoch]

/-- A history root in lookahead agrees with the ancestor walk after the anchor slot. -/
theorem Store.Reachable.lookahead_history_ancestor_of_held
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Every known block has a nonzero state root.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      block.stateRoot ≠ Vector.replicate 32 0)
    -- The handlers build a store `other` from the same anchor.
    {other : Store preset fork} (holder : Store.Reachable config anchorState anchorBlock other)
    {root readRoot : Root} {state advanced : BeaconState preset fork}
    {readBlock : BeaconBlock preset fork} {checks : SignatureChecks} {slot query : Slot}
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state)
    -- The store `other` holds the block of `readRoot`.
    (known : other.blocks[readRoot]? = some readBlock)
    -- The lookahead takes `state` to `slot`, giving `advanced`.
    (computed : lookaheadState config checks state slot = .ok advanced)
    -- The history of `advanced` gives `readRoot` at slot `query`.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- The slot `query` is at or after the slot of the anchor state.
    (later : anchorState.slot ≤ query)
    -- The walk may start with any payload status.
    (status : PayloadStatus) :
    -- The ancestor walk from `root` to slot `query` ends at `readRoot`.
    (·.root) <$> store.getAncestor { root, payloadStatus := status } query = .ok readRoot := by
  obtain ⟨block, found⟩ := reachable.known_of_blockState stored
  by_cases same : block = anchorBlock
  swap
  · -- Away from the anchor block, the state ties its header to its block.
    refine reachable.lookahead_history_ancestor_of_ne_anchor anchorSlot nonzero stored
      (fun other otherFound => ?_) computed read later status
    rw [found, Option.some.injEq] at otherFound
    exact otherFound ▸ same
  obtain ⟨post, postOk, anchored, -⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  rcases lookaheadState_eq_ok_iff.mp computed with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  · by_cases old : query < state.slot
    · -- A read before the state's slot is a read of the state itself.
      exact reachable.blockState_history_ancestor anchorSlot nonzero stored
        (getBlockRootAtSlot_of_processSlots slotsOk read old) later status
    · -- The holder knows the anchor block at the same root as this store.
      obtain ⟨anchorRoot, hashed, held⟩ := holder.anchor_known
      have rootEq : root = anchorRoot := by
        have rooted := reachable.root found
        rw [same, hashed, Except.ok.injEq] at rooted
        exact rooted.symm
      -- The held root, not the anchor store, ties the anchor state's header to the anchor block.
      have eq := holder.anchor_processSlots_root (by simpa [same] using nonzero _ _ found)
        held known ((anchored same) ▸ slotsOk) read later
      rw [← rootEq] at eq
      rw [Store.getAncestor_of_le found (same ▸ UInt64.le_trans anchorSlot later)]
      simp only [Functor.map, Except.map, eq]
  · exact reachable.blockState_history_ancestor anchorSlot nonzero stored read later status

/-- A known history root in lookahead agrees with the ancestor walk after the anchor slot. -/
theorem Store.Reachable.lookahead_history_ancestor
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Every known block has a nonzero state root.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      block.stateRoot ≠ Vector.replicate 32 0)
    {root readRoot : Root} {state advanced : BeaconState preset fork}
    {readBlock : BeaconBlock preset fork} {checks : SignatureChecks} {slot query : Slot}
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state)
    -- The store knows the block of `readRoot`.
    (known : store.blocks[readRoot]? = some readBlock)
    -- The lookahead takes `state` to `slot`, giving `advanced`.
    (computed : lookaheadState config checks state slot = .ok advanced)
    -- The history of `advanced` gives `readRoot` at slot `query`.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- The slot `query` is at or after the slot of the anchor state.
    (later : anchorState.slot ≤ query)
    -- The walk may start with any payload status.
    (status : PayloadStatus) :
    -- The ancestor walk from `root` to slot `query` ends at `readRoot`.
    (·.root) <$> store.getAncestor { root, payloadStatus := status } query = .ok readRoot :=
  reachable.lookahead_history_ancestor_of_held anchorSlot nonzero reachable stored known computed
    read later status

/-- A reachable receiver holding the tip agrees on ancestor walks above the anchor slot. -/
theorem Store.getAncestor_of_same_blocks {store receiver : Store preset fork}
    -- The handlers build the receiver from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock receiver)
    -- At a root that both stores know, they know the same block.
    (same : ∀ (r : Root) b c, store.blocks[r]? = some b →
      receiver.blocks[r]? = some c → b = c)
    {node ancestor : ForkChoiceNode} {slot : Slot}
    -- The slot is at or after that of the anchor block.
    (aboveAnchor : anchorBlock.slot ≤ slot)
    -- The receiver knows the block of the node.
    (known : ∃ block, receiver.blocks[node.root]? = some block)
    -- The walk of the first store from the node to the slot ends at `ancestor`.
    (walk : store.getAncestor node slot = .ok ancestor) :
    -- The walk of the receiver ends there too.
    receiver.getAncestor node slot = .ok ancestor := by
  apply Store.getAncestor_of_parent_chain same ?_ known walk
  intro r block parent found parentFound above held
  have notAnchor : block ≠ anchorBlock := by
    intro eq
    exact UInt64.not_le.mpr above (eq ▸ aboveAnchor)
  obtain ⟨_, _, _, provenance⟩ := reachable.blockStatesFromParents held
  obtain ⟨_, _, _, _, _, _, parentStateFound, _⟩ := provenance notAnchor
  obtain ⟨other, otherFound⟩ := reachable.known_of_blockState parentStateFound
  exact (same _ _ _ parentFound otherFound).symm ▸ otherFound

/-- An ancestor test that succeeds in one store succeeds in a reachable one with the same blocks. -/
theorem Store.isAncestor_of_same_blocks {store receiver : Store preset fork}
    -- The handlers build the receiver from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock receiver)
    -- At a root that both stores know, they know the same block.
    (same : ∀ (r : Root) b c, store.blocks[r]? = some b →
      receiver.blocks[r]? = some c → b = c)
    {node ancestor : ForkChoiceNode} {block : BeaconBlock preset fork}
    -- The first store knows `block` at the root of the ancestor.
    (sourceKnown : store.blocks[ancestor.root]? = some block)
    -- That block is at or after the slot of the anchor block.
    (aboveAnchor : anchorBlock.slot ≤ block.slot)
    -- The receiver knows the tip, and need not know the ancestor: the walk from the tip reaches it.
    (known : ∃ tip, receiver.blocks[node.root]? = some tip)
    -- In the first store, the ancestor test succeeds.
    (descends : store.isAncestor node ancestor = .ok true) :
    -- In the receiver, it succeeds too.
    receiver.isAncestor node ancestor = .ok true := by
  simp only [Store.isAncestor, Store.block_ok_iff.mpr sourceKnown, bind, Except.bind] at descends
  cases walk : store.getAncestor node block.slot with
  | error e => simp [walk] at descends
  | ok reached =>
  rw [walk] at descends
  -- The receiver walks to the same node, and holds the same block at the ancestor's root.
  have moved := Store.getAncestor_of_same_blocks reachable same aboveAnchor known walk
  have rooted : reached.root = ancestor.root := by
    by_cases gloas : .glamsterdam ≤ fork <;> simp_all [pure, Except.pure]
  obtain ⟨held, heldFound, -⟩ := Store.getAncestor_le moved
  rw [rooted] at heldFound
  obtain rfl := same _ _ _ sourceKnown heldFound
  simpa only [Store.isAncestor, Store.block_ok_iff.mpr heldFound, moved, bind, Except.bind]
    using descends

/-- Checkpoint reads agree across reachable stores holding the tip above the anchor boundary. -/
theorem Store.getCheckpointBlock_of_same_blocks {store receiver : Store preset fork}
    -- The handlers build the receiver from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock receiver)
    -- At a root that both stores know, they know the same block.
    (same : ∀ (r : Root) b c, store.blocks[r]? = some b →
      receiver.blocks[r]? = some c → b = c)
    {root checkpoint : Root} {epoch : Epoch} {boundary : Slot}
    -- The slot `boundary` is the first slot of the epoch.
    (boundaryOk : computeStartSlotAtEpoch preset epoch = .ok boundary)
    -- It is at or after the slot of the anchor block.
    (aboveAnchor : anchorBlock.slot ≤ boundary)
    -- The receiver knows the block at `root`.
    (known : ∃ block, receiver.blocks[root]? = some block)
    -- The first store reads `checkpoint` as the checkpoint block of the epoch from `root`.
    (read : store.getCheckpointBlock root epoch = .ok checkpoint) :
    -- The receiver reads the same checkpoint block.
    receiver.getCheckpointBlock root epoch = .ok checkpoint := by
  simp only [Store.getCheckpointBlock, boundaryOk, Except.mapError, bind, Except.bind] at read ⊢
  cases walk : store.getAncestor ⟨root, .pending⟩ boundary with
  | error error => simp [walk] at read
  | ok ancestor =>
    rw [Store.getAncestor_of_same_blocks reachable same aboveAnchor known walk]
    simpa [walk] using read

/-- A head state's epoch is at most the current epoch of a forward-reachable store. -/
theorem Store.ForwardReachable.headState_epoch_le {store : Store preset fork}
    (forward : Store.ForwardReachable config anchorState anchorBlock store) {head : Root}
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    {headState : BeaconState preset fork} (headRead : store.blockState head = .ok headState) :
    (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset current).toNat := by
  have le := forward.slot_le_of_blockState_of_getCurrentSlot
    (Store.blockState_ok_iff.mp headRead) currentOk
  exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le)

end EthLib.Consensus
