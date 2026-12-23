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

/-! ## Minimal forwarding histories -/

section History

private def allAbove {α : Type} (rank : α → Nat) (items : List α) (item : α) : Bool :=
  items.all fun prior => decide (rank prior < rank item)

private def HasHighestRank {α : Type} (rank : α → Nat) (items : List α) (best : α) : Prop :=
  ∀ item ∈ items, rank item ≤ rank best

private theorem exists_highestRank {α : Type} (rank : α → Nat) (head : α) (tail : List α) :
    ∃ best ∈ head :: tail, HasHighestRank rank (head :: tail) best := by
  induction tail generalizing head with
  | nil => exact ⟨head, List.mem_cons_self, by simp [HasHighestRank]⟩
  | cons next tail ih =>
    obtain ⟨best, mem, top⟩ := ih next
    by_cases le : rank head ≤ rank best
    · exact ⟨best, List.mem_cons_of_mem _ mem, by simpa [HasHighestRank] using And.intro le top⟩
    · refine ⟨head, List.mem_cons_self, ?_⟩
      intro item itemMem
      rcases List.mem_cons.mp itemMem with rfl | tailMem
      · exact Nat.le_refl _
      · exact Nat.le_trans (top _ tailMem) (Nat.le_of_not_ge le)

private theorem allAbove_eq_singleton_iff {α : Type} (rank : α → Nat) (items : List α) (best : α)
    (mem : best ∈ items) :
    allAbove rank items = allAbove rank [best] ↔ HasHighestRank rank items best := by
  constructor
  · intro eq item itemMem
    by_cases le : rank item ≤ rank best
    · exact le
    · have lt : rank best < rank item := Nat.lt_of_not_ge le
      have above : allAbove rank items item = true := by
        rw [eq]
        simp [allAbove, lt]
      have bad := of_decide_eq_true (List.all_eq_true.mp above item itemMem)
      exact absurd bad (Nat.lt_irrefl _)
  · intro top
    funext item
    rw [Bool.eq_iff_iff]
    simp only [allAbove, List.all_eq_true, decide_eq_true_eq, List.mem_singleton, forall_eq]
    exact ⟨fun all => all best mem,
      fun lt prior priorMem => Nat.lt_of_le_of_lt (top prior priorMem) lt⟩

private theorem eq_nil_of_allAbove_eq_nil {α : Type} (rank : α → Nat) (items : List α)
    (eq : allAbove rank items = allAbove rank []) : items = [] := by
  cases items with
  | nil => rfl
  | cons head tail =>
    have bad := congrFun eq head
    simp [allAbove] at bad

private theorem allAbove_append {α : Type} (rank : α → Nat) (left right : List α) (item : α) :
    allAbove rank (left ++ right) item = (allAbove rank left item && allAbove rank right item) :=
  List.all_append

private theorem allAbove_cons_of_allAbove {α : Type} (rank : α → Nat) (items : List α) (head : α)
    (newer : allAbove rank items head = true) :
    allAbove rank (head :: items) = allAbove rank [head] := by
  refine (allAbove_eq_singleton_iff rank _ _ List.mem_cons_self).mpr ?_
  intro item itemMem
  rcases List.mem_cons.mp itemMem with rfl | tailMem
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (of_decide_eq_true (List.all_eq_true.mp newer item tailMem))

private theorem exists_minimal_rank_sublist {α β : Type} (rank : α → Nat) (read : Option α → β)
    -- Input list of items.
    (items : List α) :
    -- Some sublist preserves freshness and head readout with length at most two, minimally.
    ∃ compact : List α, compact.Sublist items ∧ allAbove rank items = allAbove rank compact ∧
      read items.head? = read compact.head? ∧ compact.length ≤ 2 ∧
      (compact.length ≤ 1 ↔ items = [] ∨
        ∃ best ∈ items, HasHighestRank rank items best ∧ read items.head? = read (some best)) ∧
      ∀ other : List α, other.Sublist items → allAbove rank items = allAbove rank other →
        read items.head? = read other.head? → compact.length ≤ other.length := by
  cases items with
  | nil => exact ⟨[], .refl _, rfl, rfl, by simp, by simp, fun _ _ _ _ => Nat.zero_le _⟩
  | cons head tail =>
    by_cases one : ∃ best ∈ head :: tail,
        HasHighestRank rank (head :: tail) best ∧ read (some head) = read (some best)
    · obtain ⟨best, mem, top, eq⟩ := one
      refine ⟨[best], List.singleton_sublist.mpr mem,
        (allAbove_eq_singleton_iff rank _ _ mem).mpr top, eq,
        by simp, ⟨fun _ => .inr ⟨best, mem, top, eq⟩, fun _ => Nat.le_refl _⟩, ?_⟩
      intro other _ test _
      cases other with
      | nil => cases eq_nil_of_allAbove_eq_nil rank _ test
      | cons => simp
    · obtain ⟨best, mem, top⟩ := exists_highestRank rank head tail
      have ne : best ≠ head := by
        rintro rfl
        exact one ⟨best, mem, top, rfl⟩
      have inTail := (List.mem_cons.mp mem).resolve_left ne
      have eqAbove : allAbove rank (head :: tail) = allAbove rank [head, best] := by
        have pairTop : HasHighestRank rank [head, best] best := by
          intro item itemMem
          rcases List.mem_cons.mp itemMem with rfl | tailMem
          · exact top _ List.mem_cons_self
          · rw [List.mem_singleton.mp tailMem]
            exact Nat.le_refl _
        exact ((allAbove_eq_singleton_iff rank _ _ mem).mpr top).trans
          ((allAbove_eq_singleton_iff rank [head, best] best (by simp)).mpr pairTop).symm
      refine ⟨[head, best], (List.singleton_sublist.mpr inTail).cons_cons head, eqAbove, rfl,
        by simp, ?_, ?_⟩
      · simpa only [List.length_cons, List.length_nil, List.head?_cons, List.cons_ne_nil,
          false_or, show ¬(0 + 1 + 1 ≤ 1) by simp, false_iff] using one
      · intro other sub test rd
        by_cases short : other.length < 2
        · have len : other.length = 1 := by
            have nz : other.length ≠ 0 := by
              intro hz
              rw [List.length_eq_zero_iff.mp hz] at test
              cases eq_nil_of_allAbove_eq_nil rank _ test
            omega
          obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp len
          have hz := List.singleton_sublist.mp sub
          exact absurd ⟨z, hz, (allAbove_eq_singleton_iff rank _ _ hz).mp test, rd⟩ one
        · simp only [List.length_cons, List.length_nil]
          omega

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

/-- The latest forwarded finality update as an optimistic update, if it passes freshness. -/
def liveFinalityAsOptimistic (forwarded : LightClientForwarded preset fork) :
    Option (LightClientOptimisticUpdate preset fork) :=
  (forwarded.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
    fun update =>
      forwarded.optimisticUpdates.all fun prior =>
        decide (prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot)

private theorem liveFinalityAsOptimistic_eq (forwarded : LightClientForwarded preset fork) :
    forwarded.liveFinalityAsOptimistic =
      (forwarded.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
        (allAbove optimisticRank forwarded.optimisticUpdates) := by
  unfold liveFinalityAsOptimistic
  congr 1

/-- Two forwarding histories agree on every freshness check and on the live latest finality view. -/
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
  -- Both histories expose the same live optimistic view of their latest finality update.
  first.liveFinalityAsOptimistic = second.liveFinalityAsOptimistic

/-- One forwarding history is a sublist of another on both topics. -/
def Sublist (compact full : LightClientForwarded preset fork) : Prop :=
  -- The finality history is an ordered sublist.
  compact.finalityUpdates.Sublist full.finalityUpdates ∧
  -- The optimistic history is an ordered sublist.
  compact.optimisticUpdates.Sublist full.optimisticUpdates

private theorem sameFreshness_iff_allAbove {first second : LightClientForwarded preset fork} :
    first.SameFreshness second ↔
      allAbove finalityRank first.finalityUpdates = allAbove finalityRank second.finalityUpdates ∧
      allAbove optimisticRank first.optimisticUpdates =
        allAbove optimisticRank second.optimisticUpdates ∧
      first.liveFinalityAsOptimistic = second.liveFinalityAsOptimistic := by
  simp only [SameFreshness, all_isNewerThan_eq_allAbove, all_optimisticSlot_eq_allAbove, funext_iff]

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
  obtain ⟨finEq, optEq, liveEq⟩ := sameFreshness_iff_allAbove.mp same
  have optExt : allAbove optimisticRank (optimistics ++ first.optimisticUpdates) =
      allAbove optimisticRank (optimistics ++ second.optimisticUpdates) := by
    funext update
    rw [allAbove_append, allAbove_append, optEq]
  refine sameFreshness_iff_allAbove.mpr ⟨?_, optExt, ?_⟩
  · funext update
    rw [allAbove_append, allAbove_append, finEq]
  · cases finalities with
    | nil =>
      rw [liveFinalityAsOptimistic_eq, liveFinalityAsOptimistic_eq]
      rw [liveFinalityAsOptimistic_eq, liveFinalityAsOptimistic_eq] at liveEq
      change ((first.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
        (allAbove optimisticRank (optimistics ++ first.optimisticUpdates))) =
        ((second.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
          (allAbove optimisticRank (optimistics ++ second.optimisticUpdates)))
      have filterSplit (items : List (LightClientOptimisticUpdate preset fork))
          (head : Option (LightClientFinalityUpdate preset fork)) :
          (head.map LightClientFinalityUpdate.toOptimisticUpdate).filter
            (allAbove optimisticRank (optimistics ++ items)) =
          ((head.map LightClientFinalityUpdate.toOptimisticUpdate).filter
            (allAbove optimisticRank items)).filter (allAbove optimisticRank optimistics) := by
        rw [Option.filter_filter]
        congr 1
        funext x
        rw [allAbove_append, Bool.and_comm]
      rw [filterSplit, filterSplit]
      exact congrArg (Option.filter (allAbove optimisticRank optimistics)) liveEq
    | cons head tail =>
      rw [liveFinalityAsOptimistic_eq, liveFinalityAsOptimistic_eq]
      change ((some head).map LightClientFinalityUpdate.toOptimisticUpdate).filter
        (allAbove optimisticRank (optimistics ++ first.optimisticUpdates)) =
        ((some head).map LightClientFinalityUpdate.toOptimisticUpdate).filter
          (allAbove optimisticRank (optimistics ++ second.optimisticUpdates))
      rw [optExt]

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
  have optEq := same.validateOptimisticUpdate_eq (config := config)
    (genesisTimeMs := genesisTimeMs) (currentTimeMs := currentTimeMs) update
  cases fresh : allAbove optimisticRank first.optimisticUpdates update with
  | false =>
    have stale : first.optimisticUpdates.all
        (fun prior =>
          decide (prior.attestedHeader.beacon.slot < update.attestedHeader.beacon.slot)) =
        false := by
      rw [all_optimisticSlot_eq_allAbove, fresh]
    have ignored : first.validateOptimisticUpdate config genesisTimeMs update currentTimeMs =
        .ok (.ignore "optimistic update is not newer than a forwarded one") := by
      simp [validateOptimisticUpdate, stale, ignoreUnless, ValidationResult.andThenM,
        pure, Except.pure]
    rw [validateOptimisticUpdateAtLightClient, validateOptimisticUpdateAtLightClient, ← optEq,
      ignored]
    rfl
  | true =>
    have freshSecond : allAbove optimisticRank second.optimisticUpdates update = true := by
      rw [← all_optimisticSlot_eq_allAbove, ← same.2.1 update, all_optimisticSlot_eq_allAbove,
        fresh]
    have repeatEq :
        decide (first.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate =
          some update) =
        decide (second.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate =
          some update) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      have hitFirst : first.liveFinalityAsOptimistic = some update ↔
          first.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate =
            some update := by
        rw [liveFinalityAsOptimistic_eq]
        simp [Option.filter_eq_some_iff, fresh]
      have hitSecond : second.liveFinalityAsOptimistic = some update ↔
          second.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate =
            some update := by
        rw [liveFinalityAsOptimistic_eq]
        simp [Option.filter_eq_some_iff, freshSecond]
      rw [← hitFirst, ← hitSecond, same.2.2]
    simp only [validateOptimisticUpdateAtLightClient, optEq, repeatEq]

/-- Recording an accepted finality update is freshness-equivalent to keeping only that update. -/
theorem recordFinalityUpdate_sameFreshness_singleton
    {update : LightClientFinalityUpdate preset fork}
    -- The update passes the common finality checks.
    (accepted : forwarded.validateFinalityUpdate config genesisTimeMs update currentTimeMs =
      .ok .accept) :
    -- Keeping only the new finality update agrees on freshness with recording it.
    (forwarded.recordFinalityUpdate update).SameFreshness
      { finalityUpdates := [update]
        optimisticUpdates := forwarded.optimisticUpdates } := by
  have newer : allAbove finalityRank forwarded.finalityUpdates update = true := by
    rw [← all_isNewerThan_eq_allAbove]
    have h := (validateFinalityUpdate_eq_accept.mp accepted).1
    simp only [List.all_eq_true]
    intro prior mem
    simp only [LightClientFinalityUpdate.isNewerThan, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, and_assoc]
    exact h prior mem
  exact sameFreshness_iff_allAbove.mpr ⟨allAbove_cons_of_allAbove finalityRank _ _ newer, rfl, rfl⟩

/-- Recording an accepted optimistic update is freshness-equivalent to keeping only that update. -/
theorem recordOptimisticUpdate_sameFreshness_singleton
    {update : LightClientOptimisticUpdate preset fork}
    -- The update passes the common optimistic checks.
    (accepted : forwarded.validateOptimisticUpdate config genesisTimeMs update currentTimeMs =
      .ok .accept) :
    -- Keeping only the new optimistic update agrees on freshness with recording it.
    (forwarded.recordOptimisticUpdate update).SameFreshness
      { finalityUpdates := forwarded.finalityUpdates
        optimisticUpdates := [update] } := by
  have newer : allAbove optimisticRank forwarded.optimisticUpdates update = true := by
    rw [← all_optimisticSlot_eq_allAbove]
    have h := (validateOptimisticUpdate_eq_accept.mp accepted).1
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact h
  have optEq := allAbove_cons_of_allAbove optimisticRank _ _ newer
  refine sameFreshness_iff_allAbove.mpr ⟨rfl, optEq, ?_⟩
  rw [liveFinalityAsOptimistic_eq, liveFinalityAsOptimistic_eq]
  change (forwarded.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
    (allAbove optimisticRank (update :: forwarded.optimisticUpdates)) =
    (forwarded.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
      (allAbove optimisticRank [update])
  rw [optEq]

/-- Every history has a minimal equivalent sublist of at most two finality and one optimistic. -/
theorem exists_minimal_sublist (forwarded : LightClientForwarded preset fork) :
    -- Some compact history meets all five properties.
    ∃ compact : LightClientForwarded preset fork,
      -- `compact` is an ordered sublist on both topics.
      compact.Sublist forwarded ∧
      -- `compact` preserves all freshness checks and the live finality view.
      forwarded.SameFreshness compact ∧
      -- At most two finality updates are kept.
      compact.finalityUpdates.length ≤ 2 ∧
      -- At most one optimistic update is kept.
      compact.optimisticUpdates.length ≤ 1 ∧
      -- One finality update suffices iff empty or a highest-ranked update shares the head view.
      (compact.finalityUpdates.length ≤ 1 ↔
        forwarded.finalityUpdates = [] ∨
          ∃ best ∈ forwarded.finalityUpdates,
            (∀ prior ∈ forwarded.finalityUpdates,
              prior.isNewerThan best = false) ∧
            forwarded.liveFinalityAsOptimistic =
              ({ forwarded with finalityUpdates := [best] }).liveFinalityAsOptimistic) ∧
      -- No equivalent sublist is shorter on either topic.
      ∀ other : LightClientForwarded preset fork,
        other.Sublist forwarded → forwarded.SameFreshness other →
          compact.finalityUpdates.length ≤ other.finalityUpdates.length ∧
          compact.optimisticUpdates.length ≤ other.optimisticUpdates.length := by
  let readLive : Option (LightClientFinalityUpdate preset fork) →
      Option (LightClientOptimisticUpdate preset fork) :=
    fun head => (head.map LightClientFinalityUpdate.toOptimisticUpdate).filter
      (allAbove optimisticRank forwarded.optimisticUpdates)
  obtain ⟨fs, fsub, fage, rep, ftwo, fone, fmin⟩ :=
    exists_minimal_rank_sublist finalityRank readLive forwarded.finalityUpdates
  obtain ⟨os, osub, oage, _, _, oone, omin⟩ :=
    exists_minimal_rank_sublist optimisticRank (fun _ => ()) forwarded.optimisticUpdates
  have short : os.length ≤ 1 := by
    apply oone.mpr
    cases forwarded.optimisticUpdates with
    | nil => exact .inl rfl
    | cons head tail =>
      obtain ⟨best, mem, top⟩ := exists_highestRank optimisticRank head tail
      exact .inr ⟨best, mem, top, rfl⟩
  refine ⟨{ finalityUpdates := fs, optimisticUpdates := os }, ⟨fsub, osub⟩, ?_, ftwo, short, ?_, ?_⟩
  · refine sameFreshness_iff_allAbove.mpr ⟨fage, oage, ?_⟩
    rw [liveFinalityAsOptimistic_eq, liveFinalityAsOptimistic_eq]
    exact rep.trans (by
      change (fs.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
        (allAbove optimisticRank forwarded.optimisticUpdates) =
        (fs.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
          (allAbove optimisticRank os)
      rw [oage])
  · refine fone.trans ?_
    refine or_congr_right (exists_congr fun best => and_congr_right fun _ => and_congr ?_ ?_)
    · constructor
      · intro top prior mem
        rw [isNewerThan_eq_decide_rank, decide_eq_false_iff_not]
        exact Nat.not_lt_of_ge (top prior mem)
      · intro notNewer prior mem
        have h := notNewer prior mem
        rw [isNewerThan_eq_decide_rank, decide_eq_false_iff_not] at h
        exact Nat.le_of_not_lt h
    · rw [liveFinalityAsOptimistic_eq, liveFinalityAsOptimistic_eq]
      rfl
  · intro other sub same
    obtain ⟨finEq, optEq, liveEq⟩ := sameFreshness_iff_allAbove.mp same
    refine ⟨fmin _ sub.1 finEq ?_, omin _ sub.2 optEq rfl⟩
    rw [liveFinalityAsOptimistic_eq, liveFinalityAsOptimistic_eq] at liveEq
    change readLive forwarded.finalityUpdates.head? = readLive other.finalityUpdates.head?
    exact liveEq.trans (by
      change (other.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
        (allAbove optimisticRank other.optimisticUpdates) =
        (other.finalityUpdates.head?.map LightClientFinalityUpdate.toOptimisticUpdate).filter
          (allAbove optimisticRank forwarded.optimisticUpdates)
      rw [optEq])

end History

end LightClientForwarded

end EthLib.Consensus
