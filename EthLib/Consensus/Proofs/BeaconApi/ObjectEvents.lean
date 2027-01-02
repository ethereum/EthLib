module

public import EthLib.Consensus.BeaconApi.ObjectEvents
public import EthLib.Consensus.Proofs.BeaconApi.Publish
public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.ForkChoice.OptimisticSync

/-!
# Proofs: the events for a received object

An object whose topic has an event gives it exactly when gossip accepts the object.

A message that passes the gossip check of an endpoint gives the events it gives from a peer.

An object that a publish endpoint integrates also gives the events of an import.

A block event names a block that is new to the store, and that the store then holds.

When the store and the block are from Gloas, it names the builder and the block hash of its bid.

An envelope is imported exactly when the envelope handler accepts it.

The store then counts its payload as verified, and a new payload gives its payload event.

-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Serialization.Ssz Networking.Gossip

variable {preset : Preset} {fork : Fork}

/-! ## Gossip -/

/-- An object whose topic has an event gives it exactly when gossip accepts the object. -/
theorem eventsOfGossip_accept {outcome : ValidationResult} {message : GossipMessage preset fork}
    {event : ObjectEvent preset fork} (found : objectEventOf message = .ok (some event)) :
    eventsOfGossip outcome message = .ok [event] ↔ outcome = .accept := by
  cases outcome <;>
    simp [eventsOfGossip, ValidationResult.isAccept, found, bind, Except.bind, pure, Except.pure]

/-- An object that gossip does not accept gives no event. -/
theorem eventsOfGossip_of_not_accept {outcome : ValidationResult}
    {message : GossipMessage preset fork} (refused : outcome ≠ .accept) :
    eventsOfGossip outcome message = .ok [] := by
  cases outcome <;> simp_all [eventsOfGossip, ValidationResult.isAccept, pure, Except.pure]

/-- A received message gives an event only when the dispatch of gossip accepts it. -/
theorem receiveGossip_accept {context : SubmitContext preset fork} {seen after : Seen}
    {message : GossipMessage preset fork} {outcome : ValidationResult}
    {event : ObjectEvent preset fork} {rest : List (ObjectEvent preset fork)}
    (received : receiveGossip context seen message = .ok (outcome, after, event :: rest)) :
    outcome = .accept ∧ validateGossipMessage context.config context.checks context.setup
        context.blockHashOf seen
      context.store context.statuses context.currentTimeMs message = .ok (.accept, after) := by
  unfold receiveGossip at received
  rcases gossip : validateGossipMessage context.config context.checks context.setup
      context.blockHashOf seen
    context.store context.statuses context.currentTimeMs message with error | ⟨judged, keys⟩
  · simp [gossip, bind, Except.bind] at received
  · rw [gossip] at received
    by_cases accepted : judged = .accept
    · subst accepted
      cases events : eventsOfGossip .accept message <;>
        simp_all [bind, Except.bind, Except.mapError, pure, Except.pure]
    · simp [eventsOfGossip_of_not_accept accepted, bind, Except.bind, Except.mapError, pure,
        Except.pure] at received

/-- A message that passes gossip gives the event of its topic, with the messages seen after it.

A pool endpoint and the publish endpoints judge their objects by this same check. -/
theorem receiveGossip_of_pass {context : SubmitContext preset fork} {seen after : Seen}
    {message : GossipMessage preset fork}
    (passes : messageFailure context seen message = (none, after)) :
    receiveGossip context seen message =
      ((objectEventOf message).mapError .ssz).map fun event => (.accept, after, event.toList) := by
  unfold messageFailure at passes
  rcases gossip : validateGossipMessage context.config context.checks context.setup
      context.blockHashOf seen
    context.store context.statuses context.currentTimeMs message with error | ⟨judged, keys⟩
  · simp [gossip] at passes
  · simp only [gossip, Prod.mk.injEq] at passes
    obtain ⟨reason, rfl⟩ := passes
    cases judged <;> simp [failureReason] at reason
    simp only [receiveGossip, gossip, eventsOfGossip, ValidationResult.isAccept]
    cases objectEventOf message <;> rfl

/-- An object that a publish endpoint does not refuse gives the events it gives from a peer. -/
theorem publish_receiveGossip {context : SubmitContext preset fork} {seen : Seen}
    {level : BroadcastValidation} {message : GossipMessage preset fork}
    -- The later checks of the level, consensus and rival, then the integration into the store.
    {consensus : Unit → Option String} {rival : Unit → Bool}
    {integrate : Unit → Except ForkChoiceError (Store preset fork)}
    -- The endpoint does not refuse the object.
    (notRefused : ∀ reason,
      (publish context seen level message consensus rival integrate).1 ≠ .refused reason) :
    -- From a peer, the message fails only when the event of its topic cannot be built.
    receiveGossip context seen message =
      ((objectEventOf message).mapError .ssz).map fun event =>
        -- Else it is accepted, and the messages seen after it are those that the endpoint keeps.
        (.accept, (publish context seen level message consensus rival integrate).2.2,
          -- It gives the event of its topic, if its topic has one.
          event.toList) :=
  receiveGossip_of_pass (by simp [messageFailure, (publish_passes notRefused).2, failureReason])

/-! ## Imports -/

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {store after : Store preset fork} {optimistic : OptimisticStore preset fork}

/-- An imported block has a root, and the store after it is the one that the block handler gives. -/
theorem eventsOfBlockImport_ok {signed : SignedBeaconBlock preset fork}
    {events : List (ObjectEvent preset fork)}
    -- The import of the block gives the store `after` and the events.
    (imported : eventsOfBlockImport config checks sources store optimistic signed =
      .ok (after, events)) :
    -- The block has a root.
    ∃ root, SszType.hashTreeRoot signed.message = .ok root ∧
      -- The block handler accepts the block, with the store `after`.
      store.onBlock config checks sources signed = .ok after ∧
      -- A store that held the root before gives no event.
      events = if store.blocks.contains root then [] else
        -- Else the event has the slot, the root, the optimistic flag and the bid of the block.
        [.block
          { slot := signed.message.slot
            block := root
            executionOptimistic := optimistic.isPendingOptimistic config root signed.message
            bid := blockBid config signed.message }] := by
  unfold eventsOfBlockImport blockEvent? at imported
  rcases rooted : SszType.hashTreeRoot signed.message with error | root
  · simp [rooted, bind, Except.bind, Except.mapError] at imported
  refine ⟨root, rfl, ?_⟩
  rcases handled : store.onBlock config checks sources signed with error | stored <;>
    cases known : store.blocks.contains root <;>
    simp_all [bind, Except.bind, Except.mapError, pure, Except.pure]

/-- A block event names a block that is new to the store, and that the store then holds.

It carries the slot and the root of that block. -/
theorem eventsOfBlockImport_block {signed : SignedBeaconBlock preset fork}
    {events : List (ObjectEvent preset fork)} {event : BlockEvent}
    (imported : eventsOfBlockImport config checks sources store optimistic signed =
      .ok (after, events))
    (emitted : .block event ∈ events) :
    SszType.hashTreeRoot signed.message = .ok event.block ∧ event.slot = signed.message.slot ∧
      store.blocks[event.block]? = none ∧ after.blocks[event.block]? = some signed.message := by
  obtain ⟨root, rooted, handled, rfl⟩ := eventsOfBlockImport_ok imported
  cases known : store.blocks.contains root
  · simp only [known, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
      ObjectEvent.block.injEq] at emitted
    subst emitted
    have new : ¬ store.blocks.contains root := by simp [known]
    exact ⟨rooted, rfl, Std.TreeMap.getElem?_eq_none_of_contains_eq_false known,
      (Store.onBlock_new rooted new handled).2.1⟩
  · simp [known] at emitted

/-- A new block that the handler accepts gives its block event. -/
theorem eventsOfBlockImport_new {signed : SignedBeaconBlock preset fork} {root : Root}
    -- The block has the root `root`.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The store does not hold that root.
    (new : ¬ store.blocks.contains root)
    -- The block handler accepts the block, with the store `after`.
    (handled : store.onBlock config checks sources signed = .ok after) :
    -- The import gives the store `after` and one block event.
    eventsOfBlockImport config checks sources store optimistic signed =
      .ok (after,
        -- The event has the slot, the root, the optimistic flag and the bid of the block.
        [.block
          { slot := signed.message.slot
            block := root
            executionOptimistic := optimistic.isPendingOptimistic config root signed.message
            bid := blockBid config signed.message }]) := by
  simp [eventsOfBlockImport, blockEvent?, rooted, handled, new, bind, Except.bind, Except.mapError,
    pure, Except.pure]

/-- From Bellatrix, the flag of a block event is the flag of its pending node in other answers.

That holds when the optimistic store knows the block.

Both read a block before Gloas, by the epoch of its slot, by its root.

From Gloas both read an unknown parent payload as verified. -/
theorem isPendingOptimistic_eq_isExecutionOptimistic {root : Root}
    {block : BeaconBlock preset fork} (bellatrix : .bellatrix ≤ fork)
    (known : optimistic.blocks[root]? = some block) :
    optimistic.isPendingOptimistic config root block =
      isExecutionOptimistic config optimistic root := by
  unfold isExecutionOptimistic isNodeExecutionOptimistic
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases late : .glamsterdam ≤ blockFork config block
    · rw [optimistic.isNodeOptimisticAtFork_of_gloas gloas known late]
      simp only [OptimisticStore.isPendingOptimistic, gloas, late, and_self, ↓reduceDIte,
        OptimisticStore.isNodeOptimistic, known]
      cases knows : optimistic.knowsPayload gloas
          (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash
      · -- An unknown payload has neither a Fulu entry nor a bid at an optimistic root.
        have none : optimistic.isOptimisticPayload gloas
            (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = false := by
          rw [Bool.eq_false_iff]
          intro optimisticPayload
          rw [optimistic.isOptimisticPayload_eq_true_iff gloas] at optimisticPayload
          simp only [OptimisticStore.knowsPayload, Bool.or_eq_false_iff] at knows
          rcases optimisticPayload with fulu | ⟨_, other, _, names⟩
          · simp [fulu] at knows
          · have member : other ∈ optimistic.blocks.keys := by
              simp only [OptimisticStore.namesBlockHash, Option.any_eq_true] at names
              obtain ⟨_, found, -⟩ := names
              exact Std.TreeMap.mem_keys.mpr
                (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [found]))
            exact Bool.noConfusion (knows.2.symm.trans
              (List.any_eq_true.mpr ⟨other, member, names⟩))
        simp [none, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · simp
        rfl
    · -- A block before Gloas, by its epoch, reads its root.
      rw [optimistic.isNodeOptimisticAtFork_of_blockFork_lt gloas known (Nat.lt_of_not_le late)]
      simp [OptimisticStore.isPendingOptimistic, late, bellatrix]
  · rw [optimistic.isNodeOptimisticAtFork_of_lt_glamsterdam config (Nat.lt_of_not_le gloas)]
    simp [OptimisticStore.isPendingOptimistic, gloas, bellatrix]

/-- A node of a known block before Gloas reads as optimistic exactly when its root is.

That holds whatever the status of the node and the fork of the store.

The fork of the block is that of the epoch of its slot. -/
theorem isNodeExecutionOptimistic_of_blockFork_lt {node : ForkChoiceNode}
    {block : BeaconBlock preset fork} (known : optimistic.blocks[node.root]? = some block)
    (early : blockFork config block < .glamsterdam) :
    isNodeExecutionOptimistic config optimistic node = optimistic.isOptimistic node.root := by
  unfold isNodeExecutionOptimistic
  by_cases gloas : .glamsterdam ≤ fork
  · rw [optimistic.isNodeOptimisticAtFork_of_blockFork_lt gloas known early]
  · rw [optimistic.isNodeOptimisticAtFork_of_lt_glamsterdam config (Nat.lt_of_not_le gloas)]

/-- A block event reads the Fulu parent status even if the optimistic store lacks the block. -/
theorem blockEvent_of_fuluPayload {signed : SignedBeaconBlock preset fork}
    {events : List (ObjectEvent preset fork)} {event : BlockEvent} {flag : Bool}
    -- The import of a Gloas block gives a block event.
    (imported : eventsOfBlockImport config checks sources store optimistic signed =
      .ok (after, events))
    -- This is the event for the block.
    (emitted : .block event ∈ events)
    -- The store and the block are from Gloas.
    (gloas : .glamsterdam ≤ fork) (late : .glamsterdam ≤ blockFork config signed.message)
    -- The caller supplied the status of the parent payload by its execution block hash.
    (parent : optimistic.fuluPayloads[
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash]? = some flag) :
    -- The event reports that status.
    event.executionOptimistic = flag := by
  obtain ⟨root, -, -, rfl⟩ := eventsOfBlockImport_ok imported
  split at emitted
  · simp at emitted
  · simp only [List.mem_singleton, ObjectEvent.block.injEq] at emitted
    subst event
    simp [OptimisticStore.isPendingOptimistic, gloas, late, OptimisticStore.isOptimisticPayload,
      parent]

/-- A block event of a block from Gloas names the builder and the block hash of its bid. -/
theorem blockEvent_gloas {signed : SignedBeaconBlock preset fork}
    {events : List (ObjectEvent preset fork)} {event : BlockEvent}
    -- The import of the block gives the store `after` and the events.
    (imported : eventsOfBlockImport config checks sources store optimistic signed =
      .ok (after, events))
    -- The block event `event` is among them.
    (emitted : .block event ∈ events) :
    -- The bid of the event is the value below.
    event.bid =
      -- With a store and a block from Gloas, the event names the builder and hash of the bid.
      if gloas : .glamsterdam ≤ fork ∧ .glamsterdam ≤ blockFork config signed.message then
        some ((signed.message.body.signedExecutionPayloadBid gloas.1).message.builderIndex,
          (signed.message.body.signedExecutionPayloadBid gloas.1).message.blockHash)
      -- A block before Gloas names neither, even in a store from Gloas.
      else none := by
  obtain ⟨root, -, -, rfl⟩ := eventsOfBlockImport_ok imported
  cases known : store.blocks.contains root
  · simp only [known, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
      ObjectEvent.block.injEq] at emitted
    subst emitted
    rfl
  · simp [known] at emitted

/-- From Gloas, the handler accepted an imported envelope. -/
theorem eventsOfEnvelopeImport_ok
    -- The store is from Gloas.
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    {events : List (ObjectEvent preset fork)}
    -- The import of the envelope gives the store `after` and the events.
    (imported : eventsOfEnvelopeImport config checks sources store optimistic gloas signed =
      .ok (after, events)) :
    -- The handler of envelopes accepts it, with the store `after`.
    store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after ∧
      -- Its payload event comes when the store before it had no payload for its block.
      events = (envelopeEvent? config store optimistic gloas signed.message).toList ∧
      -- The store after it counts its payload as verified.
      after.isPayloadVerified gloas signed.message.beaconBlockRoot = true := by
  unfold eventsOfEnvelopeImport at imported
  rcases handled : store.onExecutionPayloadEnvelope config checks sources gloas signed with
    error | stored
  · simp [handled, bind, Except.bind] at imported
  · simp only [handled, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at imported
    obtain ⟨rfl, rfl⟩ := imported
    exact ⟨rfl, rfl, Store.onExecutionPayloadEnvelope_verified handled⟩

/-- From Gloas, an envelope that the handler accepts is imported, with its payload event if any.
-/
theorem eventsOfEnvelopeImport_of_accepted {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    (handled : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    eventsOfEnvelopeImport config checks sources store optimistic gloas signed =
      .ok (after, (envelopeEvent? config store optimistic gloas signed.message).toList) := by
  simp [eventsOfEnvelopeImport, handled, bind, Except.bind, pure, Except.pure]

/-- From Gloas, an envelope gives a payload event exactly when its payload is new to the store.

The event names the payload of the envelope and the optimistic flag of the full node of its block.
-/
theorem envelopeEvent?_eq_some {gloas : .glamsterdam ≤ fork}
    {envelope : ExecutionPayloadEnvelope preset fork} {event : ObjectEvent preset fork} :
    envelopeEvent? config store optimistic gloas envelope = some event ↔
      (store.payloads gloas).contains envelope.beaconBlockRoot = false ∧
        event = .executionPayload gloas (payloadEvent gloas envelope)
          (isNodeExecutionOptimistic config optimistic
            { root := envelope.beaconBlockRoot, payloadStatus := .full }) := by
  unfold envelopeEvent?
  cases h : (store.payloads gloas).contains envelope.beaconBlockRoot
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, true_and]
    exact ⟨Eq.symm, Eq.symm⟩
  · simp [h]

/-! ## Publication -/

/-- A message that passes gossip gives the event of its topic, as an item of its own. -/
theorem itemEvents_singleton_of_pass {context : SubmitContext preset fork} {seen after : Seen}
    {message : GossipMessage preset fork}
    (passes : messageFailure context seen message = (none, after)) :
    itemEvents context seen [message] = (objectEventOf message).map Option.toList := by
  simp only [itemEvents, passes, Option.isNone_none, ↓reduceIte]
  cases objectEventOf message <;> simp [bind, Except.bind, pure, Except.pure, Except.map]

/-- A message that fails gossip gives no event, as an item of its own. -/
theorem itemEvents_singleton_of_fail {context : SubmitContext preset fork} {seen : Seen}
    {message : GossipMessage preset fork} {reason : String}
    (fails : (messageFailure context seen message).1 = some reason) :
    itemEvents context seen [message] = .ok [] := by
  rcases h : messageFailure context seen message with ⟨reason', after⟩
  rw [h] at fails
  subst fails
  simp [itemEvents, h, bind, Except.bind, pure, Except.pure]

/-- An object that fails gossip is refused, with the reason of gossip, at any level. -/
theorem publish_of_fail {context : SubmitContext preset fork} {seen : Seen}
    {level : BroadcastValidation} {message : GossipMessage preset fork}
    {consensus : Unit → Option String} {rival : Unit → Bool}
    {integrate : Unit → Except ForkChoiceError (Store preset fork)} {reason : String}
    (fails : (messageFailure context seen message).1 = some reason) :
    (publish context seen level message consensus rival integrate).1 = .refused reason := by
  unfold publish
  rcases h : messageFailure context seen message with ⟨reason', after⟩
  rw [h] at fails
  subst fails
  simp [levelFailure]

variable {context : SubmitContext preset fork} {seen : Seen} {level : BroadcastValidation}

/-- A block that a publish endpoint integrates gives the store of an import and its block event.
-/
theorem publishBlock_eventsOfBlockImport {signed : SignedBeaconBlock preset fork}
    {event : Option BlockEvent}
    (integrated : (publishBlock context sources seen level signed).1 = .integrated)
    (found : blockEvent? context.config context.store optimistic signed = .ok event) :
    eventsOfBlockImport context.config context.checks sources context.store optimistic signed =
      .ok ((publishBlock context sources seen level signed).2.1, (event.map .block).toList) := by
  unfold eventsOfBlockImport
  rw [found]
  simp only [Except.mapError, bind, Except.bind, publishBlock_integrated integrated, pure,
    Except.pure]

/-- A block that a publish endpoint integrates gives its gossip event, then its block event. -/
theorem publishBlockEvents_integrated {signed : SignedBeaconBlock preset fork}
    {event : Option BlockEvent}
    -- The endpoint integrates the block into the fork choice store.
    (integrated : (publishBlock context sources seen level signed).1 = .integrated)
    -- The store before the block gives the block event `event`, none if it held the block.
    (found : blockEvent? context.config context.store optimistic signed = .ok event) :
    -- The events of the publication are those below.
    publishBlockEvents context seen optimistic signed
        (publishBlock context sources seen level signed).1 =
      -- The gossip event of the block comes first, then the block event if there is one.
      (objectEventOf (.beaconBlock signed : GossipMessage preset fork)).map fun gossip =>
        gossip.toList ++ (event.map .block).toList := by
  have notRefused : ∀ reason,
      (publishBlock context sources seen level signed).1 ≠ .refused reason := by
    intro reason refused
    rw [integrated] at refused
    cases refused
  have passes := itemEvents_singleton_of_pass (messageFailure_of_ok (publish_passes notRefused).2)
  rw [integrated]
  simp only [publishBlockEvents, passes, found]
  cases objectEventOf (.beaconBlock signed : GossipMessage preset fork) <;>
    simp [bind, Except.bind, pure, Except.pure, Except.map]

/-- A block that fails gossip gives no event at a publish endpoint. -/
theorem publishBlockEvents_of_fail {signed : SignedBeaconBlock preset fork} {reason : String}
    (fails : (messageFailure context seen (.beaconBlock signed)).1 = some reason) :
    publishBlockEvents context seen optimistic signed
      (publishBlock context sources seen level signed).1 = .ok [] := by
  rw [show (publishBlock context sources seen level signed).1 = .refused reason from
    publish_of_fail fails]
  simp [publishBlockEvents, itemEvents_singleton_of_fail fails, bind, Except.bind, pure,
    Except.pure]

/-- From Gloas, an envelope that a publish endpoint integrates gives the events of an import. -/
theorem publishEnvelope_eventsOfEnvelopeImport {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    (integrated : (publishEnvelope context sources seen level gloas signed).1 = .integrated) :
    eventsOfEnvelopeImport context.config context.checks sources context.store optimistic gloas
        signed =
      .ok ((publishEnvelope context sources seen level gloas signed).2.1,
        (envelopeEvent? context.config context.store optimistic gloas signed.message).toList) := by
  unfold eventsOfEnvelopeImport
  simp only [bind, Except.bind, publishEnvelope_integrated integrated, pure, Except.pure]

/-- From Gloas, an envelope that a publish endpoint integrates gives its gossip and payload events.
-/
theorem publishEnvelopeEvents_integrated
    -- The store is from Gloas.
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    -- The endpoint integrates the envelope into the fork choice store.
    (integrated : (publishEnvelope context sources seen level gloas signed).1 = .integrated) :
    -- The events of the publication are those below.
    publishEnvelopeEvents context seen optimistic gloas signed
        (publishEnvelope context sources seen level gloas signed).1 =
      -- The gossip event of the envelope comes first.
      (objectEventOf (.executionPayloadEnvelope gloas signed : GossipMessage preset fork)).map
        fun gossip => gossip.toList ++
          -- Then the payload event, when the store before it had no payload for its block.
          (envelopeEvent? context.config context.store optimistic gloas signed.message).toList := by
  have notRefused : ∀ reason,
      (publishEnvelope context sources seen level gloas signed).1 ≠ .refused reason := by
    intro reason refused
    rw [integrated] at refused
    cases refused
  have passes := itemEvents_singleton_of_pass (messageFailure_of_ok (publish_passes notRefused).2)
  rw [integrated]
  simp only [publishEnvelopeEvents, passes]
  cases objectEventOf (.executionPayloadEnvelope gloas signed : GossipMessage preset fork) <;>
    simp [bind, Except.bind, pure, Except.pure, Except.map]

/-- From Gloas, an envelope that fails gossip gives no event at a publish endpoint. -/
theorem publishEnvelopeEvents_of_fail {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {reason : String}
    (fails : (messageFailure context seen (.executionPayloadEnvelope gloas signed)).1 =
      some reason) :
    publishEnvelopeEvents context seen optimistic gloas signed
      (publishEnvelope context sources seen level gloas signed).1 = .ok [] := by
  rw [show (publishEnvelope context sources seen level gloas signed).1 = .refused reason from
    publish_of_fail fails]
  simp [publishEnvelopeEvents, itemEvents_singleton_of_fail fails, bind, Except.bind, pure,
    Except.pure]

end EthLib.Consensus.BeaconApi
