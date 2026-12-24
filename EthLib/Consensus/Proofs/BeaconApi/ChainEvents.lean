module

public import EthLib.Consensus.BeaconApi.ChainEvents
public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.ForkChoice.Network

/-!
# Proofs: the events of the fork choice

A head event names the head of the store after the change, with the status of its payload.

Its two dependent roots are those that the attester duties give for its epoch and the next one.

So a validator client can compare them to know when its duties change.

A finalized event comes exactly when the finalized checkpoint changes.

Each handler of the fork choice keeps the finalized checkpoint or moves it to a greater epoch.

When the stores are so related, the epoch of a finalized event is above the one before.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Fork} {optimistic : OptimisticStore preset fork}

/-- The root without a lag for an epoch is the root with a lag of one for the next epoch.

The next epoch must fit in 64 bits. -/
theorem dependentRoot_succ_of_ok {state : BeaconState preset fork} {epoch : Epoch}
    {genesisRoot root : Root} (room : epoch.toNat + 1 < 2 ^ 64)
    (read : dependentRoot state 0 epoch genesisRoot = .ok root) :
    dependentRoot state 1 (epoch + 1) genesisRoot = .ok root := by
  have next : (epoch + 1).toNat = epoch.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  have back : epoch + 1 - (1 : Nat).toUInt64 = epoch := by simp
  have same : epoch - (0 : Nat).toUInt64 = epoch := by simp
  have lagged : ¬epoch.toNat + 1 < 1 := by omega
  unfold dependentRoot at read ⊢
  simp only [next, back, same, lagged, Nat.not_lt_zero, ite_false] at read ⊢
  rcases start : computeStartSlotAtEpoch preset epoch with _ | first <;>
    simp only [start, Except.mapError, bind, Except.bind, pure, Except.pure,
      reduceCtorEq] at read ⊢
  by_cases zero : first = 0
  · simp only [zero, ite_true] at read ⊢
    exact read
  · simp only [zero, ite_false] at read ⊢
    rcases found : getBlockRootAtSlot state (first - 1) with _ | value <;>
      simp only [found, reduceCtorEq] at read ⊢
    exact read

/-- A block is not a held ancestor when the store lacks it or holds it off the chain of the node. -/
theorem isHeldAncestor_eq_false_iff {store : Store preset fork} {node : ForkChoiceNode}
    {root : Root} :
    isHeldAncestor store node root = .ok false ↔
      store.blocks[root]? = none ∨ store.isAncestor node { root } = .ok false := by
  unfold isHeldAncestor
  rw [Std.TreeMap.contains_eq_isSome_getElem?]
  rcases held : store.blocks[root]? with _ | block <;> simp [pure, Except.pure]

/-- The walk to the common ancestor passes a block that the change removed. -/
theorem commonAncestorSlot_of_removed {before after : Store preset fork}
    {node : ForkChoiceNode} {steps : Nat} {root : Root} {block : BeaconBlock preset fork}
    (found : before.blocks[root]? = some block) (removed : after.blocks[root]? = none) :
    commonAncestorSlot before after node (steps + 1) root =
      commonAncestorSlot before after node steps block.parentRoot := by
  rw [commonAncestorSlot, Store.block_ok_iff.mpr found,
    isHeldAncestor_eq_false_iff.mpr (.inl removed)]
  rfl

/-- Both heads of a move of the store, when each of three kinds of event comes, and some fields. -/
private theorem chainEvents_spec {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    -- The events of one move of the store, from `before` to `after`.
    (made : chainEvents config optimistic genesisRoot before after = .ok events) :
    -- Both stores have a head, and the store before holds the old head block.
    ∃ old new oldBlock, before.getHead config = .ok old ∧ after.getHead config = .ok new ∧
      before.block old.root = .ok oldBlock ∧
      -- A head event comes exactly when the head changes.
      ((∃ event, .head event ∈ events) ↔ headChanged old new = true) ∧
      -- It is the head event of the new head, from the slot of the old head block.
      (∀ event, .head event ∈ events →
        headEvent config after optimistic genesisRoot oldBlock.slot new = .ok event) ∧
      -- A reorganization comes exactly when the head changes off the old head block.
      ((∃ event, .chainReorg event ∈ events) ↔
        headChanged old new = true ∧ isHeldAncestor after new old.root = .ok false) ∧
      -- It names the new head block and its optimistic flag.
      (∀ event, .chainReorg event ∈ events → event.newHeadBlock = new.root ∧
        event.executionOptimistic = isNodeExecutionOptimistic config optimistic new) ∧
      -- A finalized event comes exactly when the finalized checkpoint changes.
      ((∃ event, .finalizedCheckpoint event ∈ events) ↔
        before.finalizedCheckpoint ≠ after.finalizedCheckpoint) ∧
      -- It names the new finalized checkpoint and the optimistic flag of its block.
      (∀ event, .finalizedCheckpoint event ∈ events →
        event.block = after.finalizedCheckpoint.root ∧
        event.epoch = after.finalizedCheckpoint.epoch ∧
        event.executionOptimistic =
          isExecutionOptimistic config optimistic after.finalizedCheckpoint.root) := by
  unfold chainEvents at made
  rcases h1 : before.getHead config with _ | old <;>
    rcases h2 : after.getHead config with _ | new <;>
    simp only [h1, h2, Except.mapError, bind, Except.bind, pure, Except.pure,
      reduceCtorEq] at made
  refine ⟨old, new, ?_⟩
  -- The head event reads the old head block, so its result is named first.
  rcases oldBlock : before.block old.root with _ | block <;>
    simp only [oldBlock, reduceCtorEq] at made
  refine ⟨block, rfl, rfl, rfl, ?_⟩
  -- The reorganization reads the ancestor check, so its result is named next.
  rcases ancestor : isHeldAncestor after new old.root with _ | flag <;>
    simp only [ancestor] at made
  all_goals repeat' split at made
  all_goals try (cases made; done)
  all_goals
    injection made with made
    subst made
    simp_all

/-- A head event of a change of the fork choice is that of the head of the store after it. -/
private theorem chainEvents_head_event {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : HeadEvent} (listed : .head event ∈ events) :
    ∃ head previous, after.getHead config = .ok head ∧
      headEvent config after optimistic genesisRoot previous head = .ok event := by
  obtain ⟨-, new, oldBlock, -, got, -, -, heads, -⟩ := chainEvents_spec made
  exact ⟨new, oldBlock.slot, got, heads event listed⟩

/-- A head event reads the head block, its state, and the two dependent roots of that state. -/
private theorem headEvent_spec {config : Config} {store : Store preset fork}
    {genesisRoot : Root} {previous : Slot} {head : ForkChoiceNode} {event : HeadEvent}
    -- The head event is made for the head node `head`.
    (made : headEvent config store optimistic genesisRoot previous head = .ok event) :
    -- The store holds a post state of the head block.
    ∃ state, store.blockState head.root = .ok state ∧
      -- The event names the head block.
      event.block = head.root ∧
      -- The fork of the event is that of the epoch of its slot.
      event.fork = config.consensusForkAtEpoch (computeEpochAtSlot preset event.slot) ∧
      -- The payload status is the one that the view of the fork choice gives the head.
      event.payloadStatus = viewStatus store config head ∧
      -- The current-epoch dependent root is the block root just before the previous epoch.
      dependentRoot state 1 (computeEpochAtSlot preset event.slot) genesisRoot =
        .ok event.currentEpochDependentRoot ∧
      -- The next-epoch dependent root is the block root just before the epoch of the head.
      dependentRoot state 0 (computeEpochAtSlot preset event.slot) genesisRoot =
        .ok event.nextEpochDependentRoot ∧
      -- The flag of optimistic execution is that of the head node.
      event.executionOptimistic = isNodeExecutionOptimistic config optimistic head := by
  unfold headEvent at made
  rcases h1 : store.block head.root with _ | block <;>
    rcases h2 : store.blockState head.root with _ | state <;>
    simp only [h1, h2, Except.mapError, bind, Except.bind, pure, Except.pure,
      reduceCtorEq] at made
  rcases h3 : dependentRoot state 1 (computeEpochAtSlot preset block.slot) genesisRoot
    with _ | current <;>
    rcases h4 : dependentRoot state 0 (computeEpochAtSlot preset block.slot) genesisRoot
      with _ | next <;>
    simp only [h3, h4, reduceCtorEq, Except.ok.injEq] at made
  subst made
  exact ⟨state, rfl, rfl, rfl, rfl, h3, h4, rfl⟩

/-- A head event reads the slot of its head block, which the store holds. -/
private theorem headEvent_block {config : Config} {store : Store preset fork}
    {genesisRoot : Root} {previous : Slot} {head : ForkChoiceNode} {event : HeadEvent}
    (made : headEvent config store optimistic genesisRoot previous head = .ok event) :
    ∃ block, store.blocks[head.root]? = some block ∧ event.slot = block.slot := by
  unfold headEvent at made
  rcases h1 : store.block head.root with _ | block <;>
    rcases h2 : store.blockState head.root with _ | state <;>
    simp only [h1, h2, Except.mapError, bind, Except.bind, pure, Except.pure,
      reduceCtorEq] at made
  rcases h3 : dependentRoot state 1 (computeEpochAtSlot preset block.slot) genesisRoot
    with _ | current <;>
    rcases h4 : dependentRoot state 0 (computeEpochAtSlot preset block.slot) genesisRoot
      with _ | next <;>
    simp only [h3, h4, reduceCtorEq, Except.ok.injEq] at made
  subst made
  exact ⟨block, Store.block_ok_iff.mp h1, rfl⟩

/-- A head event takes the fork of the epoch of its head block, whatever the fork of the store. -/
theorem headEvent_fork {config : Config} {store : Store preset fork}
    {genesisRoot : Root} {previous : Slot} {head : ForkChoiceNode} {event : HeadEvent}
    (made : headEvent config store optimistic genesisRoot previous head = .ok event) :
    event.fork = config.consensusForkAtEpoch (computeEpochAtSlot preset event.slot) := by
  obtain ⟨-, -, -, fork, -⟩ := headEvent_spec made
  exact fork

/-- A head block before Gloas gives a head event that reads full, whatever the fork of the store.
-/
theorem headEvent_full_before_gloas {config : Config} {store : Store preset fork}
    {genesisRoot : Root} {previous : Slot} {head : ForkChoiceNode} {event : HeadEvent}
    (made : headEvent config store optimistic genesisRoot previous head = .ok event)
    (early : config.consensusForkAtEpoch (computeEpochAtSlot preset event.slot) < .glamsterdam) :
    event.payloadStatus = .full := by
  obtain ⟨-, -, -, -, status, -⟩ := headEvent_spec made
  obtain ⟨block, found, slot⟩ := headEvent_block made
  have late : ¬(.glamsterdam ≤ blockFork config block) := by
    rw [blockFork, ← slot]
    exact Nat.not_le.mpr early
  simp [status, viewStatus, isGloasBlock, found, late]

/-- A Fulu head block gives a head event that reads full, with version fulu.

This holds in a store of any fork, so also once the clock is in Gloas.

The head node can be empty or pending there: the event still reads full. -/
theorem headEvent_fulu_head {config : Config} {store : Store preset fork}
    {genesisRoot : Root} {previous : Slot} {head : ForkChoiceNode} {event : HeadEvent}
    (made : headEvent config store optimistic genesisRoot previous head = .ok event)
    (fulu : config.consensusForkAtEpoch (computeEpochAtSlot preset event.slot) = .fusaka) :
    event.payloadStatus = .full ∧
      (ChainEvent.head event).data =
        { version := some .fulu, data := ChainEvent.headFields event : ApiEnvelope }.toJson := by
  refine ⟨headEvent_full_before_gloas made (by rw [fulu]; decide), ?_⟩
  rw [ChainEvent.data, headEvent_fork made, fulu]
  rfl

/-- An answer of the attester duties carries the dependent root of its epoch. -/
private theorem dutiesResponse_attester {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    {envelope : ApiEnvelope}
    (made : dutiesResponse config state .attester epoch indices genesisRoot = .ok envelope) :
    ∃ root, dependentRoot state 1 epoch genesisRoot = .ok root ∧
      envelope.dependentRoot = some root := by
  simp only [dutiesResponse, bind, Except.bind, pure, Except.pure] at made
  rcases duties : attesterDuties state epoch indices with _ | list <;>
    rcases root : dependentRoot state 1 epoch genesisRoot with _ | found <;>
    simp only [duties, root, reduceCtorEq, Except.ok.injEq] at made
  exact ⟨found, rfl, by rw [← made]⟩

/-- A head event names the head of the store after the change, its fork, and its payload status.
-/
theorem chainEvents_head {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : HeadEvent} (listed : .head event ∈ events) :
    ∃ head, after.getHead config = .ok head ∧ event.block = head.root ∧
      event.fork = config.consensusForkAtEpoch (computeEpochAtSlot preset event.slot) ∧
      event.payloadStatus = viewStatus after config head := by
  obtain ⟨head, previous, got, made⟩ := chainEvents_head_event made listed
  obtain ⟨-, -, block, fork, status, -⟩ := headEvent_spec made
  exact ⟨head, got, block, fork, status⟩

/-- A head event is optimistic exactly when the head node of the store after the change is. -/
theorem chainEvents_head_optimistic {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : HeadEvent} (listed : .head event ∈ events) :
    ∃ head, after.getHead config = .ok head ∧
      event.executionOptimistic = isNodeExecutionOptimistic config optimistic head := by
  obtain ⟨head, previous, got, made⟩ := chainEvents_head_event made listed
  obtain ⟨-, -, -, -, -, -, -, flag⟩ := headEvent_spec made
  exact ⟨head, got, flag⟩

/-- A head event comes exactly when the head block changes, or its payload moves from empty to full.
-/
theorem chainEvents_head_iff {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent} {old new : ForkChoiceNode}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    (oldHead : before.getHead config = .ok old) (newHead : after.getHead config = .ok new) :
    (∃ event, .head event ∈ events) ↔ headChanged old new = true := by
  obtain ⟨_, _, -, got, got', -, heads, -⟩ := chainEvents_spec made
  cases oldHead.symm.trans got
  cases newHead.symm.trans got'
  exact heads

/-- A reorganization comes exactly when the head changes and leaves the old head block behind.

The later store then lacks the old head block, or it is not an ancestor of the new head. -/
theorem chainEvents_reorg_iff {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent} {old new : ForkChoiceNode}
    -- The events come with no error.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- The earlier store has the head `old`, and the later store the head `new`.
    (oldHead : before.getHead config = .ok old) (newHead : after.getHead config = .ok new) :
    -- The events hold a reorganization.
    (∃ event, .chainReorg event ∈ events) ↔
      -- The head changed.
      headChanged old new = true ∧
        -- The later store lacks the old head block, or holds it off the chain of the new head.
        (after.blocks[old.root]? = none ∨
          after.isAncestor new { root := old.root } = .ok false) := by
  obtain ⟨_, _, -, got, got', -, -, -, reorgs, -⟩ := chainEvents_spec made
  cases oldHead.symm.trans got
  cases newHead.symm.trans got'
  rwa [isHeldAncestor_eq_false_iff] at reorgs

/-- A change that removes the old head block, as an invalid payload does, gives a reorganization. -/
theorem chainEvents_reorg_of_removed {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent} {old : ForkChoiceNode}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    (oldHead : before.getHead config = .ok old) (removed : after.blocks[old.root]? = none) :
    ∃ event, .chainReorg event ∈ events := by
  obtain ⟨_, new, -, -, newHead, -⟩ := chainEvents_spec made
  refine (chainEvents_reorg_iff made oldHead newHead).mpr ⟨?_, .inl removed⟩
  -- The later store holds the new head block, so it is not the old one.
  obtain ⟨block, held⟩ := Store.getHead_known newHead
  have moved : old.root ≠ new.root := by
    intro same
    rw [same, held] at removed
    cases removed
  simp [headChanged, moved]

/-- A reorganization names the new head block, and is optimistic exactly when the new head is. -/
theorem chainEvents_reorg_optimistic {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : ChainReorgEvent} (listed : .chainReorg event ∈ events) :
    ∃ head, after.getHead config = .ok head ∧ event.newHeadBlock = head.root ∧
      event.executionOptimistic = isNodeExecutionOptimistic config optimistic head := by
  obtain ⟨-, new, -, -, got, -, -, -, -, reorg, -⟩ := chainEvents_spec made
  exact ⟨new, got, reorg event listed⟩


/-- With at least two slots in an epoch, the epoch after that of any slot fits in 64 bits. -/
theorem computeEpochAtSlot_succ_lt (slot : Slot) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    (computeEpochAtSlot preset slot).toNat + 1 < 2 ^ 64 := by
  unfold computeEpochAtSlot
  rw [UInt64.toNat_div]
  have := slot.toNat_lt
  have : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat / 2 :=
    Nat.div_le_div_left twoSlots (by omega)
  omega

/-- The dependent roots of a head event are those of the attester duties, from the head state. -/
theorem chainEvents_dependent_roots_duties {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    -- The events of one move of the store, from `before` to `after`.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- A head event among them.
    {event : HeadEvent} (listed : .head event ∈ events) :
    -- The new store holds a post state of the head block.
    ∃ state, after.blockState event.block = .ok state ∧
      -- The first root is that of the attester duties of the epoch of the head.
      (∀ indices envelope, dutiesResponse config state .attester
          (computeEpochAtSlot preset event.slot) indices genesisRoot = .ok envelope →
        envelope.dependentRoot = some event.currentEpochDependentRoot) ∧
      -- The second is that of the next epoch when it fits, as with at least 2 slots an epoch.
      ((computeEpochAtSlot preset event.slot).toNat + 1 < 2 ^ 64 →
        ∀ indices envelope, dutiesResponse config state .attester
          (computeEpochAtSlot preset event.slot + 1) indices genesisRoot = .ok envelope →
        envelope.dependentRoot = some event.nextEpochDependentRoot) := by
  obtain ⟨head, previous, -, made⟩ := chainEvents_head_event made listed
  obtain ⟨state, got, block, -, -, current, next, -⟩ := headEvent_spec made
  refine ⟨state, by rw [block]; exact got, ?_, ?_⟩
  · intro indices envelope answer
    obtain ⟨root, read, carried⟩ := dutiesResponse_attester answer
    rw [carried, Except.ok.inj (read.symm.trans current)]
  · intro room indices envelope answer
    obtain ⟨root, read, carried⟩ := dutiesResponse_attester answer
    rw [carried, Except.ok.inj (read.symm.trans (dependentRoot_succ_of_ok room next))]

/-- At the Gloas fork epoch, the root of the PTC duties is the next-epoch root of a head event. -/
theorem chainEvents_ptc_root_at_fork {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    -- The events of one move of the store, from `before` to `after`.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- A head event among them.
    {event : HeadEvent} (listed : .head event ∈ events)
    -- The head lies in the Gloas fork epoch.
    (atFork : computeEpochAtSlot preset event.slot = config.GLOAS_FORK_EPOCH) :
    -- The new store holds a post state of the head block.
    ∃ state, after.blockState event.block = .ok state ∧
      -- The PTC duties of that epoch, from the head state, carry the next-epoch root.
      ∀ indices envelope, dutiesResponse config state .ptc config.GLOAS_FORK_EPOCH indices
          genesisRoot = .ok envelope →
        envelope.dependentRoot = some event.nextEpochDependentRoot := by
  obtain ⟨head, previous, -, made⟩ := chainEvents_head_event made listed
  obtain ⟨state, got, block, -, -, -, next, -⟩ := headEvent_spec made
  refine ⟨state, by rw [block]; exact got, fun indices envelope answer => ?_⟩
  obtain ⟨root, read, carried⟩ := dutiesResponse_ptc_root answer
  rw [ite_eq_left rfl, ← atFork] at read
  rw [carried, Except.ok.inj (read.symm.trans next)]

/-- A finalized event comes exactly when the finalized checkpoint changes. -/
theorem chainEvents_finalized_iff {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events) :
    (∃ event, .finalizedCheckpoint event ∈ events) ↔
      before.finalizedCheckpoint ≠ after.finalizedCheckpoint := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, finalized, -⟩ := chainEvents_spec made
  exact finalized

/-- A finalized event names the finalized checkpoint of the store after the change. -/
theorem chainEvents_finalized {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : FinalizedCheckpointEvent} (listed : .finalizedCheckpoint event ∈ events) :
    event.block = after.finalizedCheckpoint.root ∧
      event.epoch = after.finalizedCheckpoint.epoch := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, fields⟩ := chainEvents_spec made
  obtain ⟨block, epoch, -⟩ := fields event listed
  exact ⟨block, epoch⟩

/-- A finalized event is optimistic exactly when the pending node of the checkpoint block is. -/
theorem chainEvents_finalized_optimistic {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : FinalizedCheckpointEvent} (listed : .finalizedCheckpoint event ∈ events) :
    event.executionOptimistic =
      isExecutionOptimistic config optimistic after.finalizedCheckpoint.root := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, fields⟩ := chainEvents_spec made
  exact (fields event listed).2.2

/-- A finalized event has an epoch above the finalized epoch before the change.

That holds when the finalized checkpoint advances from one store to the other.

Each handler of the fork choice makes it advance.
-/
theorem chainEvents_finalized_epoch {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    (advance : CheckpointAdvances before.finalizedCheckpoint after.finalizedCheckpoint)
    {event : FinalizedCheckpointEvent} (listed : .finalizedCheckpoint event ∈ events) :
    before.finalizedCheckpoint.epoch < event.epoch := by
  rw [(chainEvents_finalized made listed).2]
  exact advance.epoch_lt ((chainEvents_finalized_iff made).mp ⟨event, listed⟩)

/-- After one move of a store of the fork choice, a finalized event has a greater epoch. -/
theorem chainEvents_finalized_epoch_of_handles {config : Config}
    {genesisRoot : Root} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {time : ℕ} {view : Set (Models.Network.Message preset fork)}
    {before after : Store preset fork} {events : List ChainEvent}
    -- A handler of the fork choice moves the store from `before` to `after`.
    (step : Models.Network.Handles config checks sources time view before after)
    -- The events of that move.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- A finalized event among them.
    {event : FinalizedCheckpointEvent} (listed : .finalizedCheckpoint event ∈ events) :
    -- Its epoch is greater than the old finalized epoch.
    before.finalizedCheckpoint.epoch < event.epoch :=
  chainEvents_finalized_epoch made step.checkpointsAdvance.2 listed

/-- The event of a run of the fast confirmation rule names the confirmed block and its slot. -/
theorem fastConfirmationEvent_block {store : Store preset fork} {fcr : FastConfirmationStore}
    {currentSlot : Slot} {event : FastConfirmationEvent}
    (made : fastConfirmationEvent store fcr currentSlot = .ok event) :
    ∃ block, store.block fcr.confirmedRoot = .ok block ∧
      event = { block := fcr.confirmedRoot, slot := block.slot, currentSlot } := by
  unfold fastConfirmationEvent at made
  cases h : store.block fcr.confirmedRoot <;>
    simp [h, bind, Except.bind, pure, Except.pure] at made
  exact ⟨_, rfl, made.symm⟩

end EthLib.Consensus.BeaconApi
