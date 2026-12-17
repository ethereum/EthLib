module

public import EthLib.Consensus.Gossip.LightClient

/-!
# Proofs: the outcomes of the light client topics

A node accepts an update exactly when every check of its role passes.

So an accepted update is newer than every update of its topic forwarded before.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Networking.Gossip

/-- The sync committee messages of a slot after the clock plus the disparity are not due. -/
theorem isSyncMessageDue_of_isFutureSlotAt {config : Config} {preset : Preset}
    {genesisTimeMs currentTimeMs : UInt64} {slot : Slot}
    (future : isFutureSlotAt config genesisTimeMs slot currentTimeMs = .ok true) :
    isSyncMessageDue config preset genesisTimeMs slot currentTimeMs = .ok false := by
  simp only [isSyncMessageDue, future, bind, Except.bind, ↓reduceIte, pure, Except.pure]

namespace LightClientForwarded

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {genesisTimeMs currentTimeMs : UInt64} {forwarded : LightClientForwarded preset fork}
  {store : LightClientStore preset fork} {genesisValidatorsRoot : Root}

/-! ## Finality updates -/

section Finality

variable {update : LightClientFinalityUpdate preset fork}

/-- Every node accepts a finality update exactly when both of its checks pass. -/
theorem validateFinalityUpdate_eq_accept :
    -- The checks of every node accept the update exactly when two facts hold.
    forwarded.validateFinalityUpdate config genesisTimeMs update currentTimeMs = .ok .accept ↔
      -- For each finality update forwarded before, one of two cases holds.
      (∀ prior ∈ forwarded.finalityUpdates,
        -- It finalizes an earlier slot than the new update.
        prior.finalizedHeader.beacon.slot < update.finalizedHeader.beacon.slot ∨
          -- Or it finalizes the same slot.
          (prior.finalizedHeader.beacon.slot = update.finalizedHeader.beacon.slot ∧
            -- A supermajority signed the new update.
            update.syncAggregate.hasSupermajority = true ∧
            -- No supermajority signed the earlier one.
            prior.syncAggregate.hasSupermajority = false)) ∧
      -- The sync committee messages of the signature slot are due by the clock.
      isSyncMessageDue config preset genesisTimeMs update.signatureSlot currentTimeMs =
        .ok true := by
  have newer : forwarded.finalityUpdates.all update.isNewerThan = true ↔
      ∀ prior ∈ forwarded.finalityUpdates,
        prior.finalizedHeader.beacon.slot < update.finalizedHeader.beacon.slot ∨
          (prior.finalizedHeader.beacon.slot = update.finalizedHeader.beacon.slot ∧
            update.syncAggregate.hasSupermajority = true ∧
            prior.syncAggregate.hasSupermajority = false) := by
    simp [LightClientFinalityUpdate.isNewerThan, and_assoc]
  rw [← newer]
  unfold validateFinalityUpdate
  cases forwarded.finalityUpdates.all update.isNewerThan <;>
    cases isSyncMessageDue config preset genesisTimeMs update.signatureSlot currentTimeMs <;>
    rename_i due <;> try cases due
  all_goals simp [ignoreUnless, ValidationResult.andThenM, bind, Except.bind, pure, Except.pure]

/-- A full node accepts a finality update exactly when the common checks pass on it.

The update must also be the one that the latest update of the node gives. -/
theorem validateFinalityUpdateAtFullNode_eq_accept
    {latest : Option (LightClientUpdate preset fork)} :
    forwarded.validateFinalityUpdateAtFullNode config genesisTimeMs latest update
        currentTimeMs = .ok .accept ↔
      forwarded.validateFinalityUpdate config genesisTimeMs update currentTimeMs = .ok .accept ∧
        latest.map createLightClientFinalityUpdate = some update := by
  unfold validateFinalityUpdateAtFullNode
  cases forwarded.validateFinalityUpdate config genesisTimeMs update currentTimeMs with
  | error => simp [bind, Except.bind]
  | ok first =>
    cases first <;> by_cases same : latest.map createLightClientFinalityUpdate = some update <;>
      simp [same, ignoreUnless, ValidationResult.andThen, bind, Except.bind, pure, Except.pure]

/-- A light client accepts a finality update exactly when the common checks pass on it. -/
theorem validateFinalityUpdateAtLightClient_eq_accept :
    -- The checks of a light client accept the update exactly when these facts hold.
    forwarded.validateFinalityUpdateAtLightClient config genesisTimeMs checks store
        genesisValidatorsRoot update currentTimeMs = .ok .accept ↔
      -- The checks of every node accept the update.
      forwarded.validateFinalityUpdate config genesisTimeMs update currentTimeMs = .ok .accept ∧
        -- Some slot `currentSlot` and store `next` meet the facts below.
        ∃ currentSlot next,
          -- The clock is at slot `currentSlot`.
          computeSlotAtTimeMs config genesisTimeMs currentTimeMs = .ok currentSlot ∧
          -- The store processes the update at that slot, and becomes `next`.
          processLightClientFinalityUpdate config checks store update currentSlot
            genesisValidatorsRoot = .ok next ∧
          -- The finalized header of `next` has a later slot than that of the store.
          store.finalizedHeader.beacon.slot < next.finalizedHeader.beacon.slot := by
  unfold validateFinalityUpdateAtLightClient
  cases forwarded.validateFinalityUpdate config genesisTimeMs update currentTimeMs with
  | error => simp [bind, Except.bind]
  | ok first =>
    cases first with
    | ignore => simp [bind, Except.bind, ValidationResult.andThenM, pure, Except.pure]
    | reject => simp [bind, Except.bind, ValidationResult.andThenM, pure, Except.pure]
    | accept =>
      cases clock : computeSlotAtTimeMs config genesisTimeMs currentTimeMs with
      | error => simp [bind, Except.bind, ValidationResult.andThenM]
      | ok currentSlot =>
        cases processed : processLightClientFinalityUpdate config checks store update currentSlot
            genesisValidatorsRoot with
        | error =>
          simp [processed, bind, Except.bind, ValidationResult.andThenM, pure, Except.pure]
        | ok next =>
          simp [processed, ignoreUnless, bind, Except.bind, ValidationResult.andThenM, pure,
            Except.pure]

/-- A light client rejects a finality update that its store refuses. -/
theorem validateFinalityUpdateAtLightClient_of_error {currentSlot : Slot}
    -- The error of the store.
    {error : LightClientError}
    -- The checks of every node accept the update.
    (common : forwarded.validateFinalityUpdate config genesisTimeMs update currentTimeMs =
      .ok .accept)
    -- The clock is at slot `currentSlot`.
    (clock : computeSlotAtTimeMs config genesisTimeMs currentTimeMs = .ok currentSlot)
    -- After those checks, the store refuses the update at that slot.
    (refused : processLightClientFinalityUpdate config checks store update currentSlot
      genesisValidatorsRoot = .error error) :
    -- The light client rejects the update as invalid.
    forwarded.validateFinalityUpdateAtLightClient config genesisTimeMs checks store
        genesisValidatorsRoot update currentTimeMs =
      .ok (.reject "finality update is invalid") := by
  simp [validateFinalityUpdateAtLightClient, common, clock, refused, bind, Except.bind,
    ValidationResult.andThenM, pure, Except.pure]

/-- Once a finality update is forwarded, every node ignores an update that is not newer. -/
theorem validateFinalityUpdate_recordFinalityUpdate {prior : LightClientFinalityUpdate preset fork}
    (stale : update.isNewerThan prior = false) :
    (forwarded.recordFinalityUpdate prior).validateFinalityUpdate config genesisTimeMs update
        currentTimeMs = .ok (.ignore "finality update is not newer than a forwarded one") := by
  simp [validateFinalityUpdate, recordFinalityUpdate, stale, ignoreUnless,
    ValidationResult.andThenM, pure, Except.pure]

/-- No finality update is newer than itself. -/
theorem _root_.EthLib.Consensus.LightClientFinalityUpdate.isNewerThan_self :
    update.isNewerThan update = false := by
  simp [LightClientFinalityUpdate.isNewerThan]

end Finality

/-! ## Optimistic updates -/

section Optimistic

variable {update : LightClientOptimisticUpdate preset fork}

/-- Every node accepts an optimistic update exactly when both of its checks pass.

Each update forwarded before attests an earlier slot.

The sync committee messages of the signature slot are also due by the clock. -/
theorem validateOptimisticUpdate_eq_accept :
    forwarded.validateOptimisticUpdate config genesisTimeMs update currentTimeMs = .ok .accept ↔
      (∀ prior ∈ forwarded.optimisticUpdates,
        prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot) ∧
      isSyncMessageDue config preset genesisTimeMs update.signatureSlot currentTimeMs =
        .ok true := by
  have newer : (forwarded.optimisticUpdates.all fun prior =>
        prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot) = true ↔
      ∀ prior ∈ forwarded.optimisticUpdates,
        prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot := by
    simp
  rw [← newer]
  unfold validateOptimisticUpdate
  cases forwarded.optimisticUpdates.all _ <;>
    cases isSyncMessageDue config preset genesisTimeMs update.signatureSlot currentTimeMs <;>
    rename_i due <;> try cases due
  all_goals simp [ignoreUnless, ValidationResult.andThenM, bind, Except.bind, pure, Except.pure]

/-- A full node accepts an optimistic update exactly when the common checks pass on it.

The update must also be the one that the latest update of the node gives. -/
theorem validateOptimisticUpdateAtFullNode_eq_accept
    {latest : Option (LightClientUpdate preset fork)} :
    forwarded.validateOptimisticUpdateAtFullNode config genesisTimeMs latest update
        currentTimeMs = .ok .accept ↔
      forwarded.validateOptimisticUpdate config genesisTimeMs update currentTimeMs = .ok .accept ∧
        latest.map createLightClientOptimisticUpdate = some update := by
  unfold validateOptimisticUpdateAtFullNode
  cases forwarded.validateOptimisticUpdate config genesisTimeMs update currentTimeMs with
  | error => simp [bind, Except.bind]
  | ok first =>
    cases first <;> by_cases same : latest.map createLightClientOptimisticUpdate = some update <;>
      simp [same, ignoreUnless, ValidationResult.andThen, bind, Except.bind, pure, Except.pure]

/-- A light client accepts an optimistic update exactly when the common checks pass on it. -/
theorem validateOptimisticUpdateAtLightClient_eq_accept :
    -- The checks of a light client accept the update exactly when these facts hold.
    forwarded.validateOptimisticUpdateAtLightClient config genesisTimeMs checks store
        genesisValidatorsRoot update currentTimeMs = .ok .accept ↔
      -- The checks of every node accept the update.
      forwarded.validateOptimisticUpdate config genesisTimeMs update currentTimeMs =
          .ok .accept ∧
        -- Some slot `currentSlot` and store `next` meet the facts below.
        ∃ currentSlot next,
          -- The clock is at slot `currentSlot`.
          computeSlotAtTimeMs config genesisTimeMs currentTimeMs = .ok currentSlot ∧
          -- The store processes the update at that slot, and becomes `next`.
          processLightClientOptimisticUpdate config checks store update currentSlot
            genesisValidatorsRoot = .ok next ∧
          -- The update is the optimistic part of the latest forwarded finality update.
          (forwarded.finalityUpdates.head?.map (·.toOptimisticUpdate) = some update ∨
            -- Or the optimistic header of `next` has a later slot than that of the store.
            store.optimisticHeader.beacon.slot < next.optimisticHeader.beacon.slot) := by
  unfold validateOptimisticUpdateAtLightClient
  cases forwarded.validateOptimisticUpdate config genesisTimeMs update currentTimeMs with
  | error => simp [bind, Except.bind]
  | ok first =>
    cases first with
    | ignore => simp [bind, Except.bind, ValidationResult.andThenM, pure, Except.pure]
    | reject => simp [bind, Except.bind, ValidationResult.andThenM, pure, Except.pure]
    | accept =>
      cases clock : computeSlotAtTimeMs config genesisTimeMs currentTimeMs with
      | error => simp [bind, Except.bind, ValidationResult.andThenM]
      | ok currentSlot =>
        cases processed : processLightClientOptimisticUpdate config checks store update currentSlot
            genesisValidatorsRoot with
        | error =>
          simp [processed, bind, Except.bind, ValidationResult.andThenM, pure, Except.pure]
        | ok next =>
          simp [processed, ignoreUnless, bind, Except.bind, ValidationResult.andThenM, pure,
            Except.pure, Classical.or_iff_not_imp_left]

/-- A light client rejects an optimistic update that its store refuses. -/
theorem validateOptimisticUpdateAtLightClient_of_error {currentSlot : Slot}
    -- The error of the store.
    {error : LightClientError}
    -- The checks of every node accept the update.
    (common : forwarded.validateOptimisticUpdate config genesisTimeMs update currentTimeMs =
      .ok .accept)
    -- The clock is at slot `currentSlot`.
    (clock : computeSlotAtTimeMs config genesisTimeMs currentTimeMs = .ok currentSlot)
    -- After those checks, the store refuses the update at that slot.
    (refused : processLightClientOptimisticUpdate config checks store update currentSlot
      genesisValidatorsRoot = .error error) :
    -- The light client rejects the update as invalid.
    forwarded.validateOptimisticUpdateAtLightClient config genesisTimeMs checks store
        genesisValidatorsRoot update currentTimeMs =
      .ok (.reject "optimistic update is invalid") := by
  simp [validateOptimisticUpdateAtLightClient, common, clock, refused, bind, Except.bind,
    ValidationResult.andThenM, pure, Except.pure]

/-- Once an optimistic update is forwarded, every node ignores an update of no later slot. -/
theorem validateOptimisticUpdate_recordOptimisticUpdate
    {prior : LightClientOptimisticUpdate preset fork}
    (stale : update.attestedHeader.beacon.slot ≤ prior.attestedHeader.beacon.slot) :
    (forwarded.recordOptimisticUpdate prior).validateOptimisticUpdate config genesisTimeMs
        update currentTimeMs =
      .ok (.ignore "optimistic update is not newer than a forwarded one") := by
  simp [validateOptimisticUpdate, recordOptimisticUpdate, UInt64.not_lt.mpr stale, ignoreUnless,
    ValidationResult.andThenM, pure, Except.pure]

end Optimistic

end LightClientForwarded

end EthLib.Consensus
