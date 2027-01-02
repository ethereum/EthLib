module

public import EthLib.Consensus.BeaconApi.ChainEvents
public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.ForkChoice.Network
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.ForkChoice.DependentRoot
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.RootLinks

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

/-- The check is false exactly when the store lacks the block or holds it off the node's chain. -/
theorem isHeldAncestor_eq_false_iff {store : Store preset fork} {node : ForkChoiceNode}
    {root : Root} :
    isHeldAncestor store node root = .ok false ↔
      store.blocks[root]? = none ∨ store.isAncestor node { root } = .ok false := by
  unfold isHeldAncestor
  rw [Std.TreeMap.contains_eq_isSome_getElem?]
  rcases held : store.blocks[root]? with _ | block <;> simp [pure, Except.pure]

/-- On a root whose block the store holds, the held-ancestor check is the store's ancestor check. -/
private theorem isHeldAncestor_of_held {store : Store preset fork} {node : ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} (held : store.blocks[root]? = some block) :
    isHeldAncestor store node root = store.isAncestor node { root } := by
  unfold isHeldAncestor
  rw [Std.TreeMap.contains_eq_isSome_getElem?, held]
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
      -- It names the old and the new head blocks, and the optimistic flag of the new head.
      (∀ event, .chainReorg event ∈ events → event.oldHeadBlock = old.root ∧
        event.newHeadBlock = new.root ∧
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

The later store then lacks the old head block, or that block is not an ancestor of the new head. -/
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

/-- Events that come once the old head block leaves the store hold a reorganization.

An invalid payload removes blocks from the store, and the old head block can be one of them. -/
theorem chainEvents_reorg_of_removed {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent} {old : ForkChoiceNode}
    -- The events come with no error.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- The earlier store has the head `old`.
    (oldHead : before.getHead config = .ok old)
    -- The later store lacks the old head block.
    (removed : after.blocks[old.root]? = none) :
    -- The events hold a reorganization.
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
  obtain ⟨_, new, -, -, got, -, -, -, -, reorg, -⟩ := chainEvents_spec made
  exact ⟨new, got, (reorg event listed).2⟩

/-- A common-ancestor walk from a descendant of a held block stops between their two slots. -/
private theorem commonAncestorSlot_bounds_of_getAncestor {before after : Store preset fork}
    {start reached : ForkChoiceNode} {newRoot floorRoot : Root}
    {floorBlock : BeaconBlock preset fork}
    -- The earlier store holds the floor block.
    (floorRead : before.blocks[floorRoot]? = some floorBlock)
    -- The floor block is an ancestor of the new head in the later store.
    (newAbove : after.isAncestor { root := newRoot } { root := floorRoot } = .ok true)
    -- Walking up from `start` in the earlier store reaches the floor block.
    (walk : before.getAncestor start floorBlock.slot = .ok reached)
    -- The reached node has the floor root.
    (root : reached.root = floorRoot)
    -- The fuel for the common-ancestor walk.
    (fuel : Nat) {slot : Slot}
    -- The common-ancestor walk succeeds with `slot`.
    (computed : commonAncestorSlot before after { root := newRoot } fuel start.root = .ok slot) :
    -- The returned slot lies between the floor block's slot and the starting block's slot.
    floorBlock.slot ≤ slot ∧ ∀ initial : BeaconBlock preset fork,
      before.blocks[start.root]? = some initial → slot ≤ initial.slot := by
  have afterHeld : after.blocks.contains floorRoot = true := by
    obtain ⟨_, found⟩ := Store.held_of_isAncestor newAbove
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]; rfl
  revert root fuel slot computed
  induction walk using Store.getAncestor_ok_induction with
  | stop node block found _ =>
    intro root fuel slot computed
    change node.root = floorRoot at root
    have same : block = floorBlock := Option.some.inj ((root ▸ found).symm.trans floorRead)
    subst block
    have sameSlot : floorBlock.slot = slot := by
      cases fuel with
      | zero =>
        simpa [commonAncestorSlot, Store.block_ok_iff.mpr found, bind, Except.bind, pure,
          Except.pure] using computed
      | succ fuel =>
        have test : isHeldAncestor after { root := newRoot } node.root = .ok true := by
          unfold isHeldAncestor
          simpa only [root, afterHeld, ↓reduceIte] using newAbove
        simpa [commonAncestorSlot, Store.block_ok_iff.mpr found, test, bind, Except.bind, pure,
          Except.pure] using computed
    refine ⟨UInt64.le_of_eq sameSlot, fun initial initialRead => ?_⟩
    have sameInitial := Option.some.inj (initialRead.symm.trans found)
    exact UInt64.le_of_eq (sameSlot.symm.trans (congrArg BeaconBlock.slot sameInitial).symm)
  | step node ancestor block parent found above parentFound lower walk ih =>
    intro root fuel slot computed
    have atStart (sameSlot : block.slot = slot) : floorBlock.slot ≤ slot ∧
        ∀ initial : BeaconBlock preset fork, before.blocks[node.root]? = some initial →
          slot ≤ initial.slot := by
      refine ⟨sameSlot ▸ UInt64.le_of_lt (UInt64.not_le.mp above), ?_⟩
      intro initial initialRead
      have sameInitial := Option.some.inj (initialRead.symm.trans found)
      exact UInt64.le_of_eq (sameSlot.symm.trans (congrArg BeaconBlock.slot sameInitial).symm)
    cases fuel with
    | zero =>
      have sameSlot : block.slot = slot := by
        simpa [commonAncestorSlot, Store.block_ok_iff.mpr found, bind, Except.bind, pure,
          Except.pure] using computed
      exact atStart sameSlot
    | succ fuel =>
      cases checked : isHeldAncestor after { root := newRoot } node.root with
      | error _ =>
        simp [commonAncestorSlot, Store.block_ok_iff.mpr found, checked, bind, Except.bind]
          at computed
      | ok yes =>
        cases yes with
        | false =>
          have tail : commonAncestorSlot before after { root := newRoot } fuel block.parentRoot =
              .ok slot := by
            simpa [commonAncestorSlot, Store.block_ok_iff.mpr found, checked, bind, Except.bind,
              pure, Except.pure] using computed
          obtain ⟨floor, top⟩ := ih root fuel tail
          refine ⟨floor, fun initial initialRead => ?_⟩
          have sameInitial : initial = block := Option.some.inj (initialRead.symm.trans found)
          subst initial
          exact UInt64.le_trans (top parent parentFound) (UInt64.le_of_lt lower)
        | true =>
          have sameSlot : block.slot = slot := by
            simpa [commonAncestorSlot, Store.block_ok_iff.mpr found, checked, bind, Except.bind,
              pure, Except.pure] using computed
          exact atStart sameSlot

/-- A reorganization event reads its depth from the common-ancestor walk of the two stores. -/
private theorem chainEvents_reorg_depth_eq {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent} {old new : ForkChoiceNode}
    {oldBlock : BeaconBlock preset fork}
    -- The events come with no error.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- The earlier store has the head `old`.
    (oldHead : before.getHead config = .ok old)
    -- The later store has the head `new`.
    (newHead : after.getHead config = .ok new)
    -- The earlier store holds the old head block.
    (held : before.blocks[old.root]? = some oldBlock)
    -- The events hold a reorganization.
    {event : ChainReorgEvent} (listed : .chainReorg event ∈ events) :
    -- The common-ancestor walk succeeds with some slot.
    ∃ slot, commonAncestorSlot before after { root := new.root } (oldBlock.slot.toNat + 1)
      old.root = .ok slot ∧
      -- The depth is the slot of the old head block minus that slot.
      event.depth = oldBlock.slot - slot := by
  obtain ⟨changed, reorg⟩ := (chainEvents_reorg_iff made oldHead newHead).mp ⟨event, listed⟩
  have notAnc := isHeldAncestor_eq_false_iff.mpr reorg
  unfold chainEvents at made
  simp only [oldHead, newHead, Store.block_ok_iff.mpr held, changed, notAnc,
    Except.mapError, bind, Except.bind, pure, Except.pure, reduceCtorEq] at made
  cases head : headEvent config after optimistic genesisRoot oldBlock.slot new with
  | error _ => simp [head] at made
  | ok _ =>
    cases newRead : after.block new.root with
    | error _ => simp [head, newRead] at made
    | ok _ =>
      cases found : commonAncestorSlot before after { root := new.root }
          (oldBlock.slot.toNat + 1) old.root with
      | error _ => simp [head, newRead, found] at made
      | ok slot =>
        refine ⟨slot, rfl, ?_⟩
        -- A finalized checkpoint event may follow the reorganization; it is not one.
        by_cases unchanged : before.finalizedCheckpoint = after.finalizedCheckpoint
        · simp [head, newRead, found, unchanged] at made
          subst events
          simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
            ChainEvent.chainReorg.injEq] at listed
          subst event
          rfl
        · cases checkpointRead : after.block after.finalizedCheckpoint.root with
          | error _ => simp [head, newRead, found, unchanged, checkpointRead] at made
          | ok _ =>
            simp [head, newRead, found, unchanged, checkpointRead] at made
            subst events
            simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
              ChainEvent.chainReorg.injEq] at listed
            subst event
            rfl

/-- A reorganization stays above every block of the earlier store from which both heads descend.

Its depth is at most the slot distance from the old head block to that block. -/
theorem chainEvents_reorg_depth_le_of_shared_ancestor {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    {old new : ForkChoiceNode} {floor : Root} {oldBlock floorBlock : BeaconBlock preset fork}
    -- The events come with no error.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- The earlier store has the head `old`.
    (oldHead : before.getHead config = .ok old)
    -- The later store has the head `new`.
    (newHead : after.getHead config = .ok new)
    -- The earlier store holds the old head block.
    (heldOld : before.blocks[old.root]? = some oldBlock)
    -- The earlier store holds the shared block.
    (heldFloor : before.blocks[floor]? = some floorBlock)
    -- The old head descends from the shared block in the earlier store.
    (oldAbove : before.isAncestor { root := old.root } { root := floor } = .ok true)
    -- The new head descends from the shared block in the later store.
    (newAbove : after.isAncestor { root := new.root } { root := floor } = .ok true)
    -- The events hold a reorganization.
    {event : ChainReorgEvent} (listed : .chainReorg event ∈ events) :
    -- The depth is at most the slot distance from the old head to the shared block.
    event.depth.toNat ≤ oldBlock.slot.toNat - floorBlock.slot.toNat := by
  obtain ⟨reached, oldWalk, oldRoot⟩ := Store.getAncestor_of_isAncestor heldFloor oldAbove
  obtain ⟨slot, ancestorSlot, depth⟩ :=
    chainEvents_reorg_depth_eq made oldHead newHead heldOld listed
  have bound := commonAncestorSlot_bounds_of_getAncestor heldFloor newAbove oldWalk oldRoot
    _ ancestorSlot
  rw [depth, UInt64.toNat_sub_of_le _ _ (bound.2 oldBlock heldOld)]
  exact Nat.sub_le_sub_left (UInt64.le_iff_toNat_le.mp bound.1) _

/-- A reorganization reaches back at most to a shared non-genesis finalized block.

Each store needs a viable leaf; otherwise its head need not descend from the finalized block. -/
theorem chainEvents_reorg_depth_le_of_finalized {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    {old new : ForkChoiceNode} {oldBlock floorBlock : BeaconBlock preset fork}
    -- The events come with no error.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- The earlier store has the head `old`.
    (oldHead : before.getHead config = .ok old)
    -- The later store has the head `new`.
    (newHead : after.getHead config = .ok new)
    -- The earlier store has at least one viable leaf.
    (oldViable : before.getFilteredNodeTree config ≠ .ok [])
    -- The later store has at least one viable leaf.
    (newViable : after.getFilteredNodeTree config ≠ .ok [])
    -- The shared finalized checkpoint is past genesis.
    (nonGenesis : before.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH)
    -- Both stores share the same finalized checkpoint.
    (unchanged : before.finalizedCheckpoint = after.finalizedCheckpoint)
    -- The earlier store holds the old head block.
    (heldOld : before.blocks[old.root]? = some oldBlock)
    -- The earlier store holds the finalized block.
    (heldFloor : before.blocks[before.finalizedCheckpoint.root]? = some floorBlock)
    -- The events hold a reorganization.
    {event : ChainReorgEvent} (listed : .chainReorg event ∈ events) :
    -- The depth is at most the slot distance from the old head to the finalized block.
    event.depth.toNat ≤ oldBlock.slot.toNat - floorBlock.slot.toNat := by
  have oldAbove := Store.isAncestor_finalized_of_getHead oldHead oldViable nonGenesis
  have newAbove := Store.isAncestor_finalized_of_getHead newHead newViable (unchanged ▸ nonGenesis)
  rw [← unchanged] at newAbove
  exact chainEvents_reorg_depth_le_of_shared_ancestor made oldHead newHead heldOld heldFloor
    oldAbove newAbove listed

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

/-- The store finds the attester root of a head event on the branch of its head block.

The root is the one for the epoch of the head or for the next epoch. -/
theorem chainEvents_getShufflingDependentRoot {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {before after : Store preset fork} {genesisRoot dependent : Root} {epoch : Epoch}
    {events : List ChainEvent} {event : HeadEvent}
    -- The handlers built the new store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock after)
    -- The anchor block is at or before the slot of its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state is in an epoch before the one that precedes `epoch`.
    (history : anchorState.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- Assumed: every held block has a nonzero state root, so no held state hashes to zero.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork),
      after.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- The preset gives the store one epoch of lookahead.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The events of a change of the store.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- A head event among them.
    (listed : .head event ∈ events)
    -- The root is the field of the event for its own epoch or for the next one.
    (field : (computeEpochAtSlot preset event.slot = epoch ∧
        dependent = event.currentEpochDependentRoot) ∨
      ((computeEpochAtSlot preset event.slot).toNat + 1 = epoch.toNat ∧
        dependent = event.nextEpochDependentRoot)) :
    -- The walk from the head block to the dependent slot of `epoch` ends at that root.
    after.getShufflingDependentRoot event.block epoch = .ok dependent := by
  obtain ⟨head, previous, -, emitted⟩ := chainEvents_head_event made listed
  obtain ⟨state, got, block, -, -, current, next, -⟩ := headEvent_spec emitted
  -- The next-epoch field uses lag zero at the head epoch, hence lag one at its successor.
  have headRead : dependentRoot state 1 epoch genesisRoot = .ok dependent := by
    rcases field with ⟨rfl, rfl⟩ | ⟨succ, rfl⟩
    · exact current
    · have room := succ.trans_lt epoch.toNat_lt
      have eq : computeEpochAtSlot preset event.slot + 1 = epoch := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add]; simp; omega
      rw [← eq]
      exact dependentRoot_succ_of_ok room next
  obtain ⟨query, computed, later, read⟩ := dependentRoot_atDependentSlot lag history headRead
  have walked := reached.blockState_history_ancestor anchorSlot nonzero
    (Store.blockState_ok_iff.mp got) read later .pending
  rw [block]
  exact bind_ok_iff.mpr ⟨query, mapError_ok_iff.mpr computed, walked⟩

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

/-- Within one fork, let a head event match the root of PTC duties for its epoch or the next.

The store then finds that root from the duty block and from the head block.

For each slot of the epoch, the head state gives the PTC that the duty state gives.

The other case is a held block with a zero state root. -/
theorem chainEvents_ptc_duties_of_matching_root {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {before after : Store preset fork} {genesisRoot dutyRoot : Root}
    {dutyHeld dutyState : BeaconState preset fork} {dutySlot : Slot}
    {epoch : Epoch} {indices : List ValidatorIndex} {envelope : ApiEnvelope}
    {events : List ChainEvent} {event : HeadEvent}
    -- The handlers build the store with one setting of the checks and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock after)
    -- The anchor block is at or before the slot of its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The preset gives the store one epoch of lookahead.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The API reads with a lag of one epoch only after the Gloas fork epoch.
    (postFork : config.GLOAS_FORK_EPOCH < epoch)
    -- The anchor state is in an epoch before the one that precedes the requested epoch.
    (history : anchorState.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- The store still holds the state of the block used for the duties.
    (held : after.blockStates[dutyRoot]? = some dutyHeld)
    -- The node may advance that state through empty slots before answering.
    (advanced : lookaheadState config checks dutyHeld dutySlot = .ok dutyState)
    -- The API answers the request from that state.
    (answer : dutiesResponse config dutyState .ptc epoch indices genesisRoot = .ok envelope)
    -- The events of a change of the store.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- A head event among them.
    (listed : .head event ∈ events)
    -- The event carries the root of the answer for its own epoch or the next one.
    (matchesRoot : (computeEpochAtSlot preset event.slot = epoch ∧
      envelope.dependentRoot = some event.currentEpochDependentRoot) ∨
      ((computeEpochAtSlot preset event.slot).toNat + 1 = epoch.toNat ∧
        envelope.dependentRoot = some event.nextEpochDependentRoot)) :
    -- The store and the API agree on the root and the head state gives the same committees.
    (∃ (dependent : Root) (gloas : .glamsterdam ≤ fork) (headState : BeaconState preset fork),
      -- From both blocks the store finds the root that the answer carries.
      envelope.dependentRoot = some dependent ∧
      after.getShufflingDependentRoot dutyRoot epoch = .ok dependent ∧
      after.getShufflingDependentRoot event.block epoch = .ok dependent ∧
      after.blockState event.block = .ok headState ∧
      -- Each committee that the duty state gives a slot of the epoch, the head state gives too.
      ∀ slot committee, computeEpochAtSlot preset slot = epoch →
        getPtc config dutyState gloas slot = .ok committee →
        getPtc config headState gloas slot = .ok committee) ∨
    -- Or the store holds a block whose state root is zero.
    ∃ (root : Root) (block : BeaconBlock preset fork),
      after.blocks[root]? = some block ∧ block.stateRoot = Vector.replicate 32 0 := by
  apply or_iff_not_imp_right.mpr
  intro noZero
  have nonzero := fun root block found zero => noZero ⟨root, block, found, zero⟩
  have gloas : .glamsterdam ≤ fork := by
    by_contra early
    rw [dutiesResponse_ptc_of_lt_gloas (Nat.lt_of_not_ge early)] at answer
    cases answer
  obtain ⟨dependent, dutyRead, carried⟩ := dutiesResponse_ptc_root answer
  have different : epoch ≠ config.GLOAS_FORK_EPOCH := (UInt64.ne_of_lt postFork).symm
  rw [ite_eq_right different] at dutyRead
  obtain ⟨head, previous, -, emitted⟩ := chainEvents_head_event made listed
  obtain ⟨state, got, block, -, -, current, next, -⟩ := headEvent_spec emitted
  -- The next-epoch field uses lag zero at the head epoch, hence lag one at its successor.
  have headRead : dependentRoot state 1 epoch genesisRoot = .ok dependent := by
    rw [carried] at matchesRoot
    rcases matchesRoot with ⟨rfl, same⟩ | ⟨succ, same⟩
    · rwa [Option.some.inj same]
    · have room := succ.trans_lt epoch.toNat_lt
      have eq : computeEpochAtSlot preset event.slot + 1 = epoch := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add]; simp; omega
      rw [← eq, Option.some.inj same]
      exact dependentRoot_succ_of_ok room next
  obtain ⟨query, computed, later, read⟩ := dependentRoot_atDependentSlot lag history headRead
  have stored := Store.blockState_ok_iff.mp got
  -- The anchor state cannot read a past root at or after its own slot.
  obtain ⟨headBlock, found, atSlot⟩ := headEvent_block emitted
  have other : headBlock ≠ anchorBlock := by
    intro same
    obtain ⟨post, kept, anchored, -⟩ := reached.reachable.blockStatesFromParents found
    have eq := (Option.some.inj (stored.symm.trans kept)).trans (anchored same)
    rw [eq] at read
    exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp later) (getBlockRootAtSlot_ok_iff.mp read).1
  have stateSlot := (reached.reachable.blockState_header found stored other).1.trans atSlot.symm
  -- Walk from the head first to show that the store holds the root read by the duty state.
  have walked := reached.reachable.blockState_history_ancestor anchorSlot nonzero stored read
    later .pending
  obtain ⟨node, walk, rooted⟩ := map_ok_iff.mp walked
  obtain ⟨_, known, -⟩ := Store.getAncestor_le walk
  obtain ⟨dependentSlot, slotOk, above, cached⟩ :=
    dependentRoot_atDependentSlot lag history dutyRead
  have dutyWalk := reached.reachable.lookahead_history_ancestor anchorSlot nonzero held
    (rooted ▸ known) advanced cached above .pending
  have duty : after.getShufflingDependentRoot dutyRoot epoch = .ok dependent :=
    bind_ok_iff.mpr ⟨dependentSlot, mapError_ok_iff.mpr slotOk, dutyWalk⟩
  have newHead : after.getShufflingDependentRoot head.root epoch = .ok dependent :=
    bind_ok_iff.mpr ⟨query, mapError_ok_iff.mpr computed, walked⟩
  rw [block]
  refine ⟨dependent, gloas, state, carried, duty, newHead, got, ?_⟩
  intro slot committee inEpoch assigned
  -- The head is in the duty epoch or the previous one, so its window covers the slot.
  have near : (getCurrentEpoch state).toNat = epoch.toNat ∨
      (getCurrentEpoch state).toNat + 1 = epoch.toNat := by
    rw [getCurrentEpoch, stateSlot]
    exact matchesRoot.imp (fun h => congrArg UInt64.toNat h.1) (fun h => h.1)
  rw [← inEpoch] at duty newHead
  apply reached.getPtc_of_dependentRoot anchorSlot duty newHead held stored advanced
    (lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.le_refl state.slot, rfl⟩)) assigned
  · rw [inEpoch, lag, UInt64.toNat_one]; omega
  · rw [inEpoch]; omega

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

/-! ## Cached PTC duties at the Gloas fork

The [PTC duties endpoint][ptc] uses the next-epoch root for the fork epoch.

The upgrade to Gloas fills the committee window after the final Fulu epoch transition.

[ptc]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/validator/duties/ptc.yaml#L23-L27
-/

/-- The root just before Gloas determines the held Fulu state that entered the upgrade. -/
private theorem held_of_gloas_root {config : Config} {checks : SignatureChecks}
    {anchor held : BeaconState preset .fusaka} {anchorBlock : BeaconBlock preset .fusaka}
    {store : Store preset .fusaka} {root genesisRoot dependent : Root} {start : Slot}
    {first last : BeaconState preset .glamsterdam}
    -- The handlers built the Fulu store from the anchor.
    (reached : Store.Reachable config anchor anchorBlock store)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchor.slot)
    -- No held block has a zero state root.
    (nonzero : ∀ (r : Root) (b : BeaconBlock preset .fusaka), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    -- The store holds the state from which slot processing starts.
    (stored : store.blockStates[root]? = some held)
    -- The target is the first slot of Gloas.
    (started : computeStartSlotAtEpoch preset config.GLOAS_FORK_EPOCH = .ok start)
    -- The run takes the held state through the upgrade.
    (run : processSlotsAcross config checks { fork := .fusaka, state := held } start =
      .ok { fork := .glamsterdam, state := first })
    -- Slots and blocks lead to the state that supplies the API root.
    (steps : Relation.ReflTransGen (ChainStep config checks)
      { fork := .glamsterdam, state := first } { fork := .glamsterdam, state := last })
    -- The API reads the block root at the last slot before the fork epoch.
    (read : dependentRoot last 0 config.GLOAS_FORK_EPOCH genesisRoot = .ok dependent) :
    -- The store holds the starting state at the root that the API reads.
    store.blockStates[dependent]? = some held ∨
      -- Or the store has no state at that root and the starting state is the anchor.
      (store.blockStates[dependent]? = none ∧ held = anchor) := by
  obtain ⟨pre, advanced, upgraded⟩ := processSlotsAcross_to_forkStart rfl started run
  have sameSlot := processUpgrades_slot upgraded
  have sameRoots := processUpgrades_blockRoots upgraded
  obtain ⟨earlier, atStart⟩ := processSlots_slot advanced
  -- The held state precedes the fork, so there is no fallback to the genesis root.
  have lt := UInt64.lt_iff_toNat_lt.mp earlier
  have positive : (1 : Slot) ≤ start := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have pred : (start - 1).toNat = start.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ positive
  rw [dependentRoot_eq (Nat.zero_le _) (by simpa using started)
    (show start ≠ 0 by intro h; simp [h] at positive)] at read
  -- Later Gloas steps and the upgrade itself keep the last Fulu history entry.
  have before : start - 1 < first.slot := by
    rw [sameSlot, atStart, UInt64.lt_iff_toNat_lt]
    omega
  have cached := getBlockRootAtSlot_of_chainSteps steps before (mapError_ok_iff.mp read)
  change getBlockRootAtSlot first (start - 1) = .ok dependent at cached
  rw [getBlockRootAtSlot_congr sameSlot sameRoots] at cached
  -- The walk stops at the held block even if several Fulu slots were missed.
  obtain ⟨block, found⟩ := reached.known_of_blockState stored
  have later : held.slot ≤ start - 1 := UInt64.le_iff_toNat_le.mpr (by omega)
  have above := UInt64.le_trans (reached.anchorSlot_le_of_blockState stored) later
  have below := UInt64.le_trans (reached.slot_le_of_blockState anchorSlot found stored) later
  have looked := lookaheadState_eq_ok_iff.mpr (.inl ⟨earlier, advanced⟩)
  by_cases heldDependent : ∃ b, store.blocks[dependent]? = some b
  · obtain ⟨_, dependentFound⟩ := heldDependent
    have walk := reached.lookahead_history_ancestor anchorSlot nonzero stored dependentFound
      looked cached above .pending
    rw [Store.getAncestor_of_le found below] at walk
    exact .inl ((show root = dependent from Except.ok.inj walk) ▸ stored)
  · -- A non-anchor block would authenticate its own header and hence the root.
    have isAnchor : block = anchorBlock := by
      by_contra other
      have walk := reached.lookahead_history_ancestor_of_ne_anchor anchorSlot nonzero stored
        (by intro b h; rw [found, Option.some.injEq] at h; exact h ▸ other)
        looked cached above .pending
      rw [Store.getAncestor_of_le found below] at walk
      exact heldDependent ⟨block, (show root = dependent from Except.ok.inj walk) ▸ found⟩
    obtain ⟨_, kept, anchored, -⟩ := reached.blockStatesFromParents found
    refine .inr ⟨?_, (Option.some.inj (stored.symm.trans kept)).trans (anchored isAnchor)⟩
    cases h : store.blockStates[dependent]? with
    | none => rfl
    | some => exact (heldDependent (reached.known_of_blockState h)).elim

/-- A matching next-epoch root fixes each PTC of the Gloas fork epoch.

The other case is a held Fulu block with a zero state root. -/
theorem chainEvents_ptc_duties_at_fork {config : Config} {checks : SignatureChecks}
    {anchor dutyHeld headHeld : BeaconState preset .fusaka}
    {anchorBlock : BeaconBlock preset .fusaka}
    {store : Store preset .fusaka} {dutyRoot headRoot genesisRoot : Root} {start : Slot}
    {dutyFirst headFirst dutyState headState : BeaconState preset .glamsterdam}
    {indices : List ValidatorIndex} {envelope : ApiEnvelope}
    {before after : Store preset .glamsterdam} {optimistic : OptimisticStore preset .glamsterdam}
    {events : List ChainEvent} {event : HeadEvent}
    -- The handlers built one Fulu store from the anchor.
    (reached : Store.Reachable config anchor anchorBlock store)
    -- Its anchor block is no later than its anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchor.slot)
    -- The fork epoch starts at this slot.
    (started : computeStartSlotAtEpoch preset config.GLOAS_FORK_EPOCH = .ok start)
    -- The duty branch starts at a held Fulu state.
    (dutyStored : store.blockStates[dutyRoot]? = some dutyHeld)
    -- Empty slots take it through the upgrade.
    (dutyRun : processSlotsAcross config checks { fork := .fusaka, state := dutyHeld } start =
      .ok { fork := .glamsterdam, state := dutyFirst })
    -- Slots and blocks lead to the state that answers the request.
    (toDuty : Relation.ReflTransGen (ChainStep config checks)
      { fork := .glamsterdam, state := dutyFirst } { fork := .glamsterdam, state := dutyState })
    -- The validator client caches a successful answer for the fork epoch.
    (answer : dutiesResponse config dutyState .ptc config.GLOAS_FORK_EPOCH indices genesisRoot =
      .ok envelope)
    -- A change of the Gloas store produces these events.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- One is a head event.
    (listed : .head event ∈ events)
    -- Its head is in the fork epoch.
    (atFork : computeEpochAtSlot preset event.slot = config.GLOAS_FORK_EPOCH)
    -- The answer's root equals the event's next-epoch root.
    (matchesRoot : envelope.dependentRoot = some event.nextEpochDependentRoot)
    -- The head branch also starts at a held Fulu state.
    (headStored : store.blockStates[headRoot]? = some headHeld)
    -- It too advances through the upgrade.
    (headRun : processSlotsAcross config checks { fork := .fusaka, state := headHeld } start =
      .ok { fork := .glamsterdam, state := headFirst })
    -- Its own slots and blocks lead to the head state.
    (toHead : Relation.ReflTransGen (ChainStep config checks)
      { fork := .glamsterdam, state := headFirst } { fork := .glamsterdam, state := headState })
    -- The event reads this state at the root of its block.
    (stored : after.blockState event.block = .ok headState)
    -- The state is at the slot of the head block.
    (headSlot : headState.slot = event.slot)
    -- The last epoch in the duty state's lookahead fits in 64 bits.
    (fits : (getCurrentEpoch dutyState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots in the PTC window fits in 64 bits.
    (windowFits : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- Each slot of the fork epoch has a committee in both states.
    (∀ slot, computeEpochAtSlot preset slot = config.GLOAS_FORK_EPOCH →
      ∃ committee, getPtc config dutyState (by decide) slot = .ok committee ∧
        -- The head gives exactly the committee that the duty state gives.
        getPtc config headState (by decide) slot = .ok committee) ∨
    -- Or a block in the Fulu store has a zero state root.
    ∃ (r : Root) (b : BeaconBlock preset .fusaka),
      store.blocks[r]? = some b ∧ b.stateRoot = Vector.replicate 32 0 := by
  apply or_iff_not_imp_right.mpr
  intro noZero
  have nonzero := fun r b found h => noZero ⟨r, b, found, h⟩
  -- At the fork both API reads take the root at the last Fulu slot.
  obtain ⟨dependent, dutyRead, carried⟩ := dutiesResponse_ptc_root answer
  rw [ite_eq_left rfl, Option.some.inj (carried.symm.trans matchesRoot)] at dutyRead
  obtain ⟨_, _, -, emitted⟩ := chainEvents_head_event made listed
  obtain ⟨state, got, block, -, -, -, headRead, -⟩ := headEvent_spec emitted
  rw [← block, stored, Except.ok.injEq] at got
  rw [← got, atFork] at headRead
  -- The same read determines one held state, even if the last Fulu slots were empty.
  have dutyHeldCases := held_of_gloas_root reached anchorSlot nonzero dutyStored started dutyRun
    toDuty dutyRead
  have headHeldCases := held_of_gloas_root reached anchorSlot nonzero headStored started headRun
    toHead headRead
  have sameHeld : dutyHeld = headHeld := by
    rcases dutyHeldCases with d | ⟨d, rfl⟩ <;> rcases headHeldCases with h | ⟨h, eq⟩
    · exact Option.some.inj (d.symm.trans h)
    · simp [d] at h
    · simp [d] at h
    · exact eq.symm
  -- Processing the same empty slots and upgrade is deterministic.
  subst headHeld
  have sameFirst : dutyFirst = headFirst := by
    cases Except.ok.inj (dutyRun.symm.trans headRun)
    rfl
  subst headFirst
  obtain ⟨_, advanced, upgraded⟩ := processSlotsAcross_to_forkStart rfl started dutyRun
  have firstEpoch : getCurrentEpoch dutyFirst = config.GLOAS_FORK_EPOCH := by
    rw [getCurrentEpoch, processUpgrades_slot upgraded, (processSlots_slot advanced).2]
    exact computeEpochAtSlot_computeStartSlotAtEpoch
      (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) started
  have headEpoch : getCurrentEpoch headState = config.GLOAS_FORK_EPOCH := by
    rw [getCurrentEpoch, headSlot, atFork]
  have lower : getCurrentEpoch dutyFirst ≤ getCurrentEpoch dutyState :=
    currentEpoch_le_of_chainSteps toDuty
  rw [firstEpoch, UInt64.le_iff_toNat_le] at lower
  -- The API rejects requests for epochs before the previous one.
  have recent : (getCurrentEpoch dutyState).toNat ≤ config.GLOAS_FORK_EPOCH.toNat + 1 := by
    have gloas : Fork.glamsterdam ≤ .glamsterdam := by decide
    simp only [dutiesResponse, gloas, ↓reduceDIte] at answer
    obtain ⟨_, duties, -⟩ := bind_ok_iff.mp answer
    exact (ptcDuties_ok_near duties).1
  have headFits : (getCurrentEpoch headState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 :=
    by rw [headEpoch]; omega
  intro slot inEpoch
  -- The window bounds give both reads, including slots the assignment search skipped.
  have forkLe := UInt64.le_of_eq inEpoch.symm
  obtain ⟨assigned, dutyOk⟩ := getPtc_exists (state := dutyState) (config := config)
    (slot := slot) (by decide) preset.slotsPerEpoch_toNat_pos fits windowFits
    forkLe (by rw [inEpoch]; exact recent) (by rw [inEpoch]; omega)
  obtain ⟨seated, headOk⟩ := getPtc_exists (state := headState) (config := config)
    (slot := slot) (by decide) preset.slotsPerEpoch_toNat_pos headFits windowFits
    forkLe (by rw [inEpoch, headEpoch]; omega)
    (by rw [inEpoch, headEpoch]; omega)
  -- Both committees trace back through their own branches to the first Gloas window.
  have committeesAgree := getPtc_eq_of_chainSteps toDuty toHead (by dsimp only; decide)
    (by dsimp only; rw [inEpoch, firstEpoch]; omega) fits headFits windowFits dutyOk headOk
  exact ⟨assigned, dutyOk, committeesAgree ▸ headOk⟩

section AncestorCacheRollback

/-! ## Cached ancestor roots across reorganizations -/

open EthLib.Consensus.Models EthLib.Consensus.Models.Network

variable {config : Config} {before after : Store preset fork} {old new : ForkChoiceNode}
  {querySlot : Slot}

/-- The block root that the walk from a node to a slot reaches, whatever its payload status. -/
private def ancestorRoot (store : Store preset fork) (node : ForkChoiceNode) (slot : Slot) :=
  (·.root) <$> store.getAncestor node slot

/-- Two nodes with the same root walk to the same ancestor root at any slot. -/
private theorem ancestorRoot_of_root_eq {node other : ForkChoiceNode}
    (same : node.root = other.root) (slot : Slot) :
    ancestorRoot after node slot = ancestorRoot after other slot := by
  unfold ancestorRoot
  rw [Store.getAncestor_root node .pending, Store.getAncestor_root other .pending, same]

/-- A held descendant is at or above its held ancestor, and agrees with it on roots below it. -/
private theorem ancestorRoot_eq_of_isAncestor {ancestor node : ForkChoiceNode}
    {ancestorBlock nodeBlock : BeaconBlock preset fork}
    (ancestorHeld : after.blocks[ancestor.root]? = some ancestorBlock)
    (nodeHeld : after.blocks[node.root]? = some nodeBlock)
    (descends : after.isAncestor node { root := ancestor.root } = .ok true) :
    ancestorBlock.slot ≤ nodeBlock.slot ∧ ∀ slot, slot ≤ ancestorBlock.slot →
      ancestorRoot after ancestor slot = ancestorRoot after node slot := by
  obtain ⟨found, foundHeld, le⟩ := Store.slot_le_of_isAncestor
    (ancestor := { root := ancestor.root }) ancestorHeld descends
  cases Option.some.inj (foundHeld.symm.trans nodeHeld)
  obtain ⟨reached, walk, root⟩ := Store.getAncestor_of_isAncestor ancestorHeld descends
  refine ⟨le, fun slot below => ?_⟩
  rw [ancestorRoot_of_root_eq (other := reached) root.symm slot]
  unfold ancestorRoot
  rw [Store.getAncestor_trans below walk]

/-- A common-ancestor walk that succeeds starts from a block of the earlier store. -/
private theorem held_of_commonAncestorSlot {slot : Slot} {root : Root} {fuel : ℕ}
    (walk : commonAncestorSlot before after new fuel root = .ok slot) :
    ∃ block, before.blocks[root]? = some block := by
  cases read : before.block root with
  | ok block => exact ⟨block, Store.block_ok_iff.mp read⟩
  | error _ =>
    cases fuel with
    | zero =>
      change (do return (← before.block root).slot) = Except.ok slot at walk
      simp only [read, bind, Except.bind, reduceCtorEq] at walk
    | succ fuel =>
      rw [commonAncestorSlot.eq_2] at walk
      simp only [read, bind, Except.bind, reduceCtorEq] at walk

/-- The common-ancestor slot is at or below both nodes, which agree on ancestor roots up to it. -/
private theorem commonAncestorSlot_agrees
    -- Parent blocks in the later store have strictly smaller slots.
    (lower : after.ParentsBelow)
    -- Every block held before is still held after.
    (kept : ∀ {root : Root} {block : BeaconBlock preset fork}, before.blocks[root]? = some block →
      after.blocks[root]? = some block)
    {oldBlock newBlock : BeaconBlock preset fork}
    -- The later store holds the block of the new node.
    (newHeld : after.blocks[new.root]? = some newBlock) {fuel : ℕ} {slot : Slot}
    -- The earlier store holds the block of the old node.
    (oldHeld : before.blocks[old.root]? = some oldBlock)
    -- The fuel exceeds the slot of the old block, so the walk never runs out.
    (enough : oldBlock.slot.toNat < fuel)
    -- The common-ancestor walk succeeds with `slot`.
    (walk : commonAncestorSlot before after new fuel old.root = .ok slot) :
    -- The slot is at or below both blocks.
    slot ≤ oldBlock.slot ∧ slot ≤ newBlock.slot ∧
      -- Both heads agree on every ancestor root up to that slot.
      ∀ below, below ≤ slot → ancestorRoot after old below = ancestorRoot after new below := by
  induction fuel generalizing old oldBlock with
  | zero => omega
  | succ fuel ih =>
    rw [commonAncestorSlot.eq_2] at walk
    simp only [Store.block_ok_iff.mpr oldHeld, isHeldAncestor_of_held (kept oldHeld), bind,
      Except.bind] at walk
    cases test : after.isAncestor new { root := old.root } with
    | error _ => simp only [test, reduceCtorEq] at walk
    | ok flag =>
      cases flag with
      | true =>
        simp only [test, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at walk
        subst slot
        exact ⟨UInt64.le_refl _, ancestorRoot_eq_of_isAncestor (kept oldHeld) newHeld test⟩
      | false =>
        simp only [test, Bool.false_eq_true, ↓reduceIte] at walk
        obtain ⟨parent, parentHeld⟩ := held_of_commonAncestorSlot walk
        have parentLower := lower _ _ _ (kept oldHeld) (kept parentHeld)
        have smaller : parent.slot.toNat < oldBlock.slot.toNat := parentLower
        let parentNode : ForkChoiceNode :=
          { root := oldBlock.parentRoot,
            payloadStatus := Store.parentPayloadStatus oldBlock parent }
        obtain ⟨atParent, atNew, agree⟩ :=
          ih (old := parentNode) parentHeld (by omega) walk
        have belowOld := UInt64.lt_of_le_of_lt atParent parentLower
        refine ⟨UInt64.le_of_lt belowOld, atNew, fun below le => ?_⟩
        have above : ¬ oldBlock.slot ≤ below := fun atMost =>
          (Nat.not_le_of_gt belowOld) (UInt64.le_trans atMost le)
        unfold ancestorRoot
        rw [Store.getAncestor_step (kept oldHeld) above (kept parentHeld) parentLower]
        exact agree below le

/-- Across one move, an ancestor root survives or a reorganization has its common ancestor below. -/
private theorem ancestorRoot_or_reorg_step {oldBlock newBlock : BeaconBlock preset fork}
    {genesisRoot : Root} {events : List ChainEvent}
    -- Parent blocks in the later store have strictly smaller slots.
    (lower : after.ParentsBelow)
    -- Every block held before is still held after.
    (kept : ∀ {root : Root} {block : BeaconBlock preset fork}, before.blocks[root]? = some block →
      after.blocks[root]? = some block)
    -- The earlier store has the head `old`.
    (oldHead : before.getHead config = .ok old)
    -- The later store has the head `new`.
    (newHead : after.getHead config = .ok new)
    -- The earlier store holds the old head block.
    (oldHeld : before.blocks[old.root]? = some oldBlock)
    -- The later store holds the new head block.
    (newHeld : after.blocks[new.root]? = some newBlock)
    -- The events of the move come with no error.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- The queried slot is at or below the old head block.
    (through : querySlot ≤ oldBlock.slot) :
    -- Either the queried slot is at or below the new head block.
    (querySlot ≤ newBlock.slot ∧
        -- And both heads reach the same root at the queried slot.
        ancestorRoot after old querySlot = ancestorRoot after new querySlot) ∨
      -- Or the events hold a reorganization from the old to the new head.
      ∃ event, .chainReorg event ∈ events ∧ event.oldHeadBlock = old.root ∧
        event.newHeadBlock = new.root ∧
        -- Its depth is at most the old head slot, so the subtraction below does not wrap.
        event.depth ≤ oldBlock.slot ∧
        -- Its common ancestor slot, the old head slot minus the depth, is below the queried slot.
        oldBlock.slot - event.depth < querySlot := by
  by_cases same : old.root = new.root
  · have oldKept := kept oldHeld
    rw [same, newHeld, Option.some.injEq] at oldKept
    subst newBlock
    exact .inl ⟨through, ancestorRoot_of_root_eq same querySlot⟩
  have changed : headChanged old new = true := by simp [headChanged, same]
  cases test : after.isAncestor new { root := old.root } with
  | error _ =>
    -- A failing ancestor check makes the events fail.
    unfold chainEvents at made
    simp only [oldHead, newHead, Store.block_ok_iff.mpr oldHeld, changed, ↓reduceIte,
      isHeldAncestor_of_held (kept oldHeld), test, Except.mapError, bind, Except.bind] at made
    cases event : headEvent config after optimistic genesisRoot oldBlock.slot new <;>
      simp only [event, reduceCtorEq] at made
  | ok flag =>
    cases flag with
    | true =>
      obtain ⟨le, agree⟩ := ancestorRoot_eq_of_isAncestor (kept oldHeld) newHeld test
      exact .inl ⟨UInt64.le_trans through le, agree querySlot through⟩
    | false =>
      obtain ⟨event, listed⟩ :=
        (chainEvents_reorg_iff made oldHead newHead).mpr ⟨changed, .inr test⟩
      obtain ⟨slot, walk, depth⟩ := chainEvents_reorg_depth_eq made oldHead newHead oldHeld listed
      obtain ⟨_, _, -, got, got', -, -, -, -, names, -⟩ := chainEvents_spec made
      cases oldHead.symm.trans got
      cases newHead.symm.trans got'
      obtain ⟨oldName, newName, -⟩ := names event listed
      obtain ⟨atOld, atNew, agree⟩ := commonAncestorSlot_agrees (new := { root := new.root })
        lower kept newHeld oldHeld (Nat.lt_succ_self _) walk
      by_cases safe : querySlot ≤ slot
      · exact .inl ⟨UInt64.le_trans safe atNew, (agree querySlot safe).trans
          (ancestorRoot_of_root_eq (node := { root := new.root }) (other := new) rfl querySlot)⟩
      have distance := UInt64.toNat_sub_of_le _ _ atOld
      have bounded : oldBlock.slot - slot ≤ oldBlock.slot := by
        change (oldBlock.slot - slot).toNat ≤ oldBlock.slot.toNat
        omega
      refine .inr ⟨event, listed, oldName, newName, depth ▸ bounded, ?_⟩
      rw [depth]
      change (oldBlock.slot - (oldBlock.slot - slot)).toNat < querySlot.toNat
      change ¬ querySlot.toNat ≤ slot.toNat at safe
      rw [UInt64.toNat_sub_of_le _ _ bounded]
      omega

/-- Along an execution, the block root that the head reaches at a slot survives on the later head.

Otherwise a reorganization, where the head still reached it, has its common ancestor below the slot.
-/
theorem chainEvents_ancestor_or_reorg {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν}
    -- An execution of the fork-choice protocol, whose handlers never remove a block.
    (e : Execution (forkChoice config checks sources signed sends) J)
    {u : ν} {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The observed node starts from a store reachable from an anchor state and block.
    (start : Store.Reachable config anchorState anchorBlock (e.start u))
    -- The anchor block is at or before the anchor state's slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The event counts, non-decreasing, at which the node computes its head and its events.
    (sample : ℕ → ℕ) (ordered : Monotone sample)
    -- The heads, head blocks, optimistic stores and event batches by index, and the genesis root.
    (heads : ℕ → ForkChoiceNode) (headBlocks : ℕ → BeaconBlock preset fork)
    (optimistic : ℕ → OptimisticStore preset fork) (genesisRoot : Root)
    (batch : ℕ → List ChainEvent)
    {first last : ℕ}
    -- The observation window runs from index `first` to index `last`.
    (range : first ≤ last)
    -- No block at the anchor's parent root reaches the node by the end of the window.
    (unknown : ((e.world (sample last)).state u).blocks[anchorBlock.parentRoot]? = none)
    -- At every index in the window, the node computes its head.
    (got : ∀ j, first ≤ j → j ≤ last →
      ((e.world (sample j)).state u).getHead config = .ok (heads j))
    -- The head blocks, which the node holds as it computes those heads.
    (held : ∀ j, first ≤ j → j ≤ last →
      ((e.world (sample j)).state u).blocks[(heads j).root]? = some (headBlocks j))
    -- Between consecutive indices, the node emits its chain events.
    (stream : ∀ j, first ≤ j → j < last →
      chainEvents config (optimistic j) genesisRoot ((e.world (sample j)).state u)
        ((e.world (sample (j + 1))).state u) = .ok (batch j))
    -- The queried slot is at or below the first head block.
    (through : querySlot ≤ (headBlocks first).slot)
    {cached : ForkChoiceNode}
    -- The first head reaches `cached`, the latest block at or before the queried slot.
    (read : ((e.world (sample first)).state u).getAncestor (heads first) querySlot = .ok cached) :
    -- Either the last head still reaches the cached root, whatever its payload status.
    (∃ answer, ((e.world (sample last)).state u).getAncestor (heads last) querySlot = .ok answer ∧
        answer.root = cached.root ∧
        -- And the queried slot is still at or below the last head block.
        querySlot ≤ (headBlocks last).slot) ∨
      -- Or at some move of the window, the head before it still reaches the cached root.
      ∃ j, first ≤ j ∧ j < last ∧
        (∃ answer, ((e.world (sample j)).state u).getAncestor (heads j) querySlot = .ok answer ∧
          answer.root = cached.root) ∧
        -- And the events of that move hold a reorganization from that head to the next one.
        ∃ event, .chainReorg event ∈ batch j ∧ event.oldHeadBlock = (heads j).root ∧
          event.newHeadBlock = (heads (j + 1)).root ∧
          -- Its depth is at most the old head slot, so the subtraction below does not wrap.
          event.depth ≤ (headBlocks j).slot ∧
          -- Its common ancestor slot, the old head slot minus the depth, is below the queried slot.
          (headBlocks j).slot - event.depth < querySlot := by
  -- The claim for every index of the window, by induction from `first`.
  have progress : ∀ k, first ≤ k → k ≤ last →
      (∃ answer, ((e.world (sample k)).state u).getAncestor (heads k) querySlot = .ok answer ∧
        answer.root = cached.root ∧ querySlot ≤ (headBlocks k).slot) ∨
      ∃ j, first ≤ j ∧ j < k ∧
        (∃ answer, ((e.world (sample j)).state u).getAncestor (heads j) querySlot = .ok answer ∧
          answer.root = cached.root) ∧
        ∃ event, .chainReorg event ∈ batch j ∧ event.oldHeadBlock = (heads j).root ∧
          event.newHeadBlock = (heads (j + 1)).root ∧ event.depth ≤ (headBlocks j).slot ∧
          (headBlocks j).slot - event.depth < querySlot := by
    intro k firstLe
    induction k, firstLe using Nat.le_induction with
    | base => exact fun _ => .inl ⟨cached, read, rfl, through⟩
    | succ j firstLe ih =>
      intro upper
      have atMost := Nat.le_of_succ_le upper
      rcases ih atMost with ⟨answer, walk, same, bound⟩ | ⟨l, firstLeL, lt, witness⟩
      · have next := ordered (Nat.le_succ j)
        have reach := e.reachable_of_start start (sample (j + 1))
        -- The anchor's parent stays unknown, as blocks are kept until the end of the window.
        have missing :
            ((e.world (sample (j + 1))).state u).blocks[anchorBlock.parentRoot]? = none := by
          cases found : ((e.world (sample (j + 1))).state u).blocks[anchorBlock.parentRoot]? with
          | none => rfl
          | some _ =>
            have atEnd := e.blocks_of_le (ordered upper) found
            rw [unknown] at atEnd
            contradiction
        have lower := reach.parentsBelow anchorSlot missing
        have firstLeNext := Nat.le_succ_of_le firstLe
        rcases ancestorRoot_or_reorg_step lower (fun found => e.blocks_of_le next found)
            (got j firstLe atMost) (got _ firstLeNext upper) (held j firstLe atMost)
            (held _ firstLeNext upper) (stream j firstLe upper) bound with
          ⟨le, agree⟩ | cut
        · have saved := Store.getAncestor_of_blocks
            (after := (e.world (sample (j + 1))).state u) (fun found => e.blocks_of_le next found)
            walk
          left
          unfold ancestorRoot at agree
          rw [saved] at agree
          cases now :
              ((e.world (sample (j + 1))).state u).getAncestor (heads (j + 1)) querySlot with
          | error _ => simp only [now, Functor.map, Except.map, reduceCtorEq] at agree
          | ok reached =>
            simp only [now, Functor.map, Except.map, Except.ok.injEq] at agree
            exact ⟨reached, rfl, agree.symm.trans same, le⟩
        · exact .inr ⟨j, firstLe, Nat.lt_succ_self _, ⟨answer, walk, same⟩, cut⟩
      · exact .inr ⟨l, firstLeL, Nat.lt_succ_of_lt lt, witness⟩
  exact progress last range (Nat.le_refl _)

end AncestorCacheRollback

end EthLib.Consensus.BeaconApi
