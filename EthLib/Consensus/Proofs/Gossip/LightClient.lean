module

public import EthLib.Consensus.Gossip.LightClient

/-!
# Proofs: the outcomes of the light client topics

A node accepts an update exactly when every check of its role passes.

So an accepted update is newer than every update of its topic forwarded before.

While each recorded update is newer, a history stays equivalent to its latest update of each topic.

Every check then gives the same outcome on the history and on those latest updates.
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

/-! ## Keeping only the latest forwarded updates -/

section History

private def allAbove {α : Type} (rank : α → Nat) (items : List α) (item : α) : Bool :=
  items.all fun prior => decide (rank prior < rank item)

private theorem allAbove_append {α : Type} (rank : α → Nat) (left right : List α) (item : α) :
    allAbove rank (left ++ right) item = (allAbove rank left item && allAbove rank right item) :=
  List.all_append

private theorem allAbove_cons_of_allAbove {α : Type} (rank : α → Nat) (items : List α) (head : α)
    (newer : allAbove rank items head = true) :
    allAbove rank (head :: items) = allAbove rank [head] := by
  funext item
  simp only [allAbove, List.all_cons, List.all_nil, Bool.and_true]
  cases lt : decide (rank head < rank item) with
  | false => rfl
  | true =>
    simp only [Bool.true_and, List.all_eq_true, decide_eq_true_eq]
    intro prior mem
    exact Nat.lt_trans (of_decide_eq_true (List.all_eq_true.mp newer prior mem))
      (of_decide_eq_true lt)

private def finalityRank (update : LightClientFinalityUpdate preset fork) : Nat :=
  2 * update.finalizedHeader.beacon.slot.toNat + update.syncAggregate.hasSupermajority.toNat

private def optimisticRank (update : LightClientOptimisticUpdate preset fork) : Nat :=
  update.attestedHeader.beacon.slot.toNat

private theorem isNewerThan_eq_decide_rank (update prior : LightClientFinalityUpdate preset fork) :
    update.isNewerThan prior = decide (finalityRank prior < finalityRank update) := by
  rw [Bool.eq_iff_iff, LightClientFinalityUpdate.isNewerThan, finalityRank, finalityRank]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  cases update.syncAggregate.hasSupermajority <;> cases prior.syncAggregate.hasSupermajority <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, Bool.true_eq_false,
      and_true, and_false, or_false] <;> omega

private theorem all_isNewerThan_eq_allAbove (items : List (LightClientFinalityUpdate preset fork))
    (update : LightClientFinalityUpdate preset fork) :
    items.all update.isNewerThan = allAbove finalityRank items update := by
  simp only [allAbove, funext (isNewerThan_eq_decide_rank update)]

private theorem all_optimisticSlot_eq_allAbove
    (items : List (LightClientOptimisticUpdate preset fork))
    (update : LightClientOptimisticUpdate preset fork) :
    items.all (fun prior =>
      decide (prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot)) =
      allAbove optimisticRank items update := by
  apply congrArg (List.all items)
  funext prior
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  rfl

/-- Two histories agree on both freshness checks and on their latest finality update. -/
def SameFreshness (first second : LightClientForwarded preset fork) : Prop :=
  -- Both histories accept the same finality updates as newer.
  (∀ update : LightClientFinalityUpdate preset fork,
    first.finalityUpdates.all update.isNewerThan =
    second.finalityUpdates.all update.isNewerThan) ∧
  -- Both histories accept the same optimistic updates as newer.
  (∀ update : LightClientOptimisticUpdate preset fork,
    first.optimisticUpdates.all
      (fun prior =>
        decide (prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot)) =
    second.optimisticUpdates.all
      (fun prior =>
        decide (prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot))) ∧
  -- Both histories have the same latest forwarded finality update, which a light client reads.
  first.finalityUpdates.head? = second.finalityUpdates.head?

private theorem sameFreshness_iff_allAbove {first second : LightClientForwarded preset fork} :
    first.SameFreshness second ↔
      allAbove finalityRank first.finalityUpdates = allAbove finalityRank second.finalityUpdates ∧
      allAbove optimisticRank first.optimisticUpdates =
        allAbove optimisticRank second.optimisticUpdates ∧
      first.finalityUpdates.head? = second.finalityUpdates.head? := by
  simp only [SameFreshness, all_isNewerThan_eq_allAbove, all_optimisticSlot_eq_allAbove, funext_iff]

/-- Every history is freshness-equivalent to itself. -/
theorem SameFreshness.refl (forwarded : LightClientForwarded preset fork) :
    forwarded.SameFreshness forwarded :=
  ⟨fun _ => rfl, fun _ => rfl, rfl⟩

/-- Freshness equivalence is symmetric. -/
theorem SameFreshness.symm {first second : LightClientForwarded preset fork}
    (same : first.SameFreshness second) : second.SameFreshness first :=
  ⟨fun update => (same.1 update).symm, fun update => (same.2.1 update).symm, same.2.2.symm⟩

/-- Freshness equivalence is transitive. -/
theorem SameFreshness.trans {first second third : LightClientForwarded preset fork}
    (firstSecond : first.SameFreshness second) (secondThird : second.SameFreshness third) :
    first.SameFreshness third :=
  ⟨fun update => (firstSecond.1 update).trans (secondThird.1 update),
    fun update => (firstSecond.2.1 update).trans (secondThird.2.1 update),
    firstSecond.2.2.trans secondThird.2.2⟩

/-- Prepending the same updates to two freshness-equivalent histories preserves equivalence. -/
theorem SameFreshness.prepend {first second : LightClientForwarded preset fork}
    -- The two starting histories agree on freshness.
    (same : first.SameFreshness second)
    -- New finality updates prepended to both histories.
    (finalities : List (LightClientFinalityUpdate preset fork))
    -- New optimistic updates prepended to both histories.
    (optimistics : List (LightClientOptimisticUpdate preset fork)) :
    -- The extended histories remain freshness-equivalent.
    SameFreshness
      { finalityUpdates := finalities ++ first.finalityUpdates
        optimisticUpdates := optimistics ++ first.optimisticUpdates }
      { finalityUpdates := finalities ++ second.finalityUpdates
        optimisticUpdates := optimistics ++ second.optimisticUpdates } := by
  obtain ⟨finEq, optEq, headEq⟩ := sameFreshness_iff_allAbove.mp same
  refine sameFreshness_iff_allAbove.mpr ⟨?_, ?_, ?_⟩
  · funext update
    rw [allAbove_append, allAbove_append, finEq]
  · funext update
    rw [allAbove_append, allAbove_append, optEq]
  · cases finalities with
    | nil => exact headEq
    | cons head tail => rfl

/-- Freshness-equivalent histories give the same common finality validation result. -/
theorem SameFreshness.validateFinalityUpdate_eq {first second : LightClientForwarded preset fork}
    (same : first.SameFreshness second) (update : LightClientFinalityUpdate preset fork) :
    first.validateFinalityUpdate config genesisTimeMs update currentTimeMs =
      second.validateFinalityUpdate config genesisTimeMs update currentTimeMs := by
  rw [validateFinalityUpdate, validateFinalityUpdate, same.1 update]

/-- Freshness-equivalent histories give the same common optimistic validation result. -/
theorem SameFreshness.validateOptimisticUpdate_eq {first second : LightClientForwarded preset fork}
    (same : first.SameFreshness second) (update : LightClientOptimisticUpdate preset fork) :
    first.validateOptimisticUpdate config genesisTimeMs update currentTimeMs =
      second.validateOptimisticUpdate config genesisTimeMs update currentTimeMs := by
  rw [validateOptimisticUpdate, validateOptimisticUpdate, same.2.1 update]

/-- Freshness-equivalent histories give the same full-node finality validation result. -/
theorem SameFreshness.validateFinalityUpdateAtFullNode_eq
    {first second : LightClientForwarded preset fork} (same : first.SameFreshness second)
    (latest : Option (LightClientUpdate preset fork))
    (update : LightClientFinalityUpdate preset fork) :
    first.validateFinalityUpdateAtFullNode config genesisTimeMs latest update currentTimeMs =
      second.validateFinalityUpdateAtFullNode config genesisTimeMs latest update currentTimeMs := by
  simp only [validateFinalityUpdateAtFullNode, same.validateFinalityUpdate_eq update]

/-- Freshness-equivalent histories give the same full-node optimistic validation result. -/
theorem SameFreshness.validateOptimisticUpdateAtFullNode_eq
    {first second : LightClientForwarded preset fork} (same : first.SameFreshness second)
    (latest : Option (LightClientUpdate preset fork))
    (update : LightClientOptimisticUpdate preset fork) :
    first.validateOptimisticUpdateAtFullNode config genesisTimeMs latest update currentTimeMs =
      second.validateOptimisticUpdateAtFullNode config genesisTimeMs latest update
        currentTimeMs := by
  simp only [validateOptimisticUpdateAtFullNode, same.validateOptimisticUpdate_eq update]

/-- Freshness-equivalent histories give the same light-client finality validation result. -/
theorem SameFreshness.validateFinalityUpdateAtLightClient_eq
    {first second : LightClientForwarded preset fork} (same : first.SameFreshness second)
    (update : LightClientFinalityUpdate preset fork) :
    first.validateFinalityUpdateAtLightClient config genesisTimeMs checks store
      genesisValidatorsRoot update currentTimeMs =
    second.validateFinalityUpdateAtLightClient config genesisTimeMs checks store
      genesisValidatorsRoot update currentTimeMs := by
  simp only [validateFinalityUpdateAtLightClient, same.validateFinalityUpdate_eq update]

/-- Freshness-equivalent histories give the same light-client optimistic validation result. -/
theorem SameFreshness.validateOptimisticUpdateAtLightClient_eq
    {first second : LightClientForwarded preset fork} (same : first.SameFreshness second)
    (update : LightClientOptimisticUpdate preset fork) :
    first.validateOptimisticUpdateAtLightClient config genesisTimeMs checks store
      genesisValidatorsRoot update currentTimeMs =
    second.validateOptimisticUpdateAtLightClient config genesisTimeMs checks store
      genesisValidatorsRoot update currentTimeMs := by
  simp only [validateOptimisticUpdateAtLightClient, same.validateOptimisticUpdate_eq update,
    same.2.2]

/-- A newer finality update, once recorded, is the only finality update that freshness needs. -/
theorem recordFinalityUpdate_sameFreshness_singleton
    {update : LightClientFinalityUpdate preset fork}
    -- The update is newer than every finality update forwarded before.
    (newer : ∀ prior ∈ forwarded.finalityUpdates, update.isNewerThan prior = true) :
    -- Keeping only the new finality update agrees on freshness with recording it.
    (forwarded.recordFinalityUpdate update).SameFreshness
      { finalityUpdates := [update]
        optimisticUpdates := forwarded.optimisticUpdates } := by
  have above : allAbove finalityRank forwarded.finalityUpdates update = true := by
    rw [← all_isNewerThan_eq_allAbove, List.all_eq_true]
    exact newer
  exact sameFreshness_iff_allAbove.mpr ⟨allAbove_cons_of_allAbove finalityRank _ _ above, rfl, rfl⟩

/-- A newer optimistic update, once recorded, is the only optimistic update that freshness needs. -/
theorem recordOptimisticUpdate_sameFreshness_singleton
    {update : LightClientOptimisticUpdate preset fork}
    -- Each optimistic update forwarded before attests an earlier slot.
    (newer : ∀ prior ∈ forwarded.optimisticUpdates,
      prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot) :
    -- Keeping only the new optimistic update agrees on freshness with recording it.
    (forwarded.recordOptimisticUpdate update).SameFreshness
      { finalityUpdates := forwarded.finalityUpdates
        optimisticUpdates := [update] } := by
  have above : allAbove optimisticRank forwarded.optimisticUpdates update = true := by
    rw [← all_optimisticSlot_eq_allAbove]
    simpa only [List.all_eq_true, decide_eq_true_eq] using newer
  exact sameFreshness_iff_allAbove.mpr
    ⟨rfl, allAbove_cons_of_allAbove optimisticRank _ _ above, rfl⟩

/-- The history cut to the latest forwarded update of each topic. -/
def latestOnly (forwarded : LightClientForwarded preset fork) : LightClientForwarded preset fork
    where
  -- The latest forwarded finality update, if any.
  finalityUpdates := forwarded.finalityUpdates.take 1
  -- The latest forwarded optimistic update, if any.
  optimisticUpdates := forwarded.optimisticUpdates.take 1

/-- Recording a newer finality update keeps a history equivalent to its latest updates. -/
theorem SameFreshness.latestOnly_recordFinalityUpdate
    {update : LightClientFinalityUpdate preset fork}
    -- The history agrees on freshness with its latest updates.
    (sameAsCut : forwarded.SameFreshness forwarded.latestOnly)
    -- The update is newer than every finality update forwarded before.
    (newer : ∀ prior ∈ forwarded.finalityUpdates, update.isNewerThan prior = true) :
    -- After the update is recorded, the history still agrees with its latest updates.
    (forwarded.recordFinalityUpdate update).SameFreshness
      (forwarded.recordFinalityUpdate update).latestOnly :=
  (recordFinalityUpdate_sameFreshness_singleton newer).trans ⟨fun _ => rfl, sameAsCut.2.1, rfl⟩

/-- Recording a newer optimistic update keeps a history equivalent to its latest updates. -/
theorem SameFreshness.latestOnly_recordOptimisticUpdate
    {update : LightClientOptimisticUpdate preset fork}
    -- The history agrees on freshness with its latest updates.
    (sameAsCut : forwarded.SameFreshness forwarded.latestOnly)
    -- Each optimistic update forwarded before attests an earlier slot.
    (newer : ∀ prior ∈ forwarded.optimisticUpdates,
      prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot) :
    -- After the update is recorded, the history still agrees with its latest updates.
    (forwarded.recordOptimisticUpdate update).SameFreshness
      (forwarded.recordOptimisticUpdate update).latestOnly :=
  (recordOptimisticUpdate_sameFreshness_singleton newer).trans
    ⟨sameAsCut.1, fun _ => rfl, sameAsCut.2.2⟩

end History

end LightClientForwarded

end EthLib.Consensus
