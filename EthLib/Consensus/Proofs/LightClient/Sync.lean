module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.LightClient.Sync
import EthLib.Serialization.Proofs.Ssz.Type.ValueEquality
import EthLib.Base.Proofs.CodeInjective
import EthLib.Consensus.Proofs.Time
import Batteries.Data.UInt

/-!
# Proofs: the light client sync protocol

One theorem each says when applying, forcing or processing an update succeeds.

It also gives the store that the step returns.

The ranking of updates is a strict weak order.

The slots of a store never move back.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- Two errors with one code come from one constructor. -/
theorem LightClientError.code_injective (e₁ e₂ : LightClientError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective LightClientError.code

/-- A root lifted into the errors of the light client is the root it was. -/
theorem LightClientError.liftRoot_ok {α : Type} {result : Except Err α} {value : α} :
    liftRoot result = .ok value ↔ result = .ok value := by
  cases result <;> simp [liftRoot, Except.mapError]

/-- Two light client headers with one SSZ value have one beacon header, at every fork. -/
theorem LightClientHeader.beacon_eq_of_sameSszValue {preset : Preset} {fork : Fork}
    {first second : LightClientHeader preset fork}
    (same : sameSszValue first second = true) : first.beacon = second.beacon := by
  obtain ⟨⟨slot₁, proposer₁, parent₁, state₁, body₁⟩, _, _, _⟩ := first
  obtain ⟨⟨slot₂, proposer₂, parent₂, state₂, body₂⟩, _, _, _⟩ := second
  have values := beq_iff_eq.mp same
  -- The beacon header is the first field, so its five values come first in both sequences.
  simp only [SszType.toValue, SszFields.toValues, Value.seq.injEq, List.cons.injEq] at values
  obtain ⟨⟨slot, proposer, parent, state, body, -⟩, -⟩ := values
  simp only [Value.uint.injEq, Value.bytes.injEq, ByteArray.mk.injEq, UInt64.toNat_inj,
    Vector.toArray_inj]
    at slot proposer parent state body
  simp only [slot, proposer, parent, state, body]

/-- A light client header with the SSZ value of the empty header has slot zero, at every fork. -/
theorem LightClientHeader.slot_eq_zero_of_sameSszValue_empty {preset : Preset} {fork : Fork}
    {header : LightClientHeader preset fork}
    (same : sameSszValue header (LightClientHeader.empty preset fork) = true) :
    header.beacon.slot = 0 :=
  congrArg (·.slot) (LightClientHeader.beacon_eq_of_sameSszValue same)

/-- When Capella starts after genesis, a header at a slot from Capella is not the empty header. -/
theorem LightClientHeader.sameSszValue_empty_eq_false_of_capella_ne_zero {config : Config}
    {preset : Preset} {fork : Fork} {header : LightClientHeader preset fork}
    (later : config.CAPELLA_FORK_EPOCH ≠ 0)
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot) :
    sameSszValue header (LightClientHeader.empty preset fork) = false := by
  -- The empty header has slot zero, whose epoch is zero, below the start of Capella.
  refine Bool.eq_false_iff.mpr fun same => later ?_
  rw [LightClientHeader.slot_eq_zero_of_sameSszValue_empty same, computeEpochAtSlot_zero] at started
  exact UInt64.le_zero_iff.mp started

/-- No update ranks above itself. -/
theorem isBetterUpdate_self {preset : Preset} {fork : Fork}
    (update : LightClientUpdate preset fork) : isBetterUpdate update update = false := by
  simp [isBetterUpdate]

section Steps

variable {preset : Preset} {fork : Fork}

/-- No more members sign than the sync committee has. -/
theorem SyncAggregate.participants_le (aggregate : SyncAggregate preset) :
    aggregate.participants ≤ preset.SYNC_COMMITTEE_SIZE.toNat := by
  unfold SyncAggregate.participants
  simpa using List.count_le_length (a := true) (l := aggregate.syncCommitteeBits.bits.toList)

/-- Initializing a store succeeds exactly when the fork, header, root, and branch all pass. -/
theorem initializeLightClientStore_eq_ok_iff {config : Config} {trustedBlockRoot : Root}
    {bootstrap : LightClientBootstrap preset fork} {store : LightClientStore preset fork} :
    -- Initializing a store from the bootstrap gives `store` exactly when all checks pass.
    initializeLightClientStore config trustedBlockRoot bootstrap = .ok store ↔
      -- The fork is Altair or later, so it has a light client.
      .altair ≤ fork ∧
      -- The bootstrap header is valid for the fork of its slot.
      isValidLightClientHeader config bootstrap.header = .ok true ∧
      -- The beacon header root matches the trusted block root.
      SszType.hashTreeRoot bootstrap.header.beacon = .ok trustedBlockRoot ∧
      -- The current sync committee climbs to the state root by its normalized branch.
      ∃ leaf gindex,
        SszType.hashTreeRoot bootstrap.currentSyncCommittee = .ok leaf ∧
        currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
          bootstrap.header.beacon.slot = .ok gindex ∧
        isValidNormalizedMerkleBranch leaf bootstrap.currentSyncCommitteeBranch.toList gindex
          bootstrap.header.beacon.stateRoot = .ok true ∧
        -- The new store holds the bootstrap header and committee, with zero signer counts.
        store = {
          finalizedHeader := bootstrap.header
          currentSyncCommittee := bootstrap.currentSyncCommittee
          nextSyncCommittee := SyncCommittee.empty preset
          bestValidUpdate := none
          optimisticHeader := bootstrap.header
          previousMaxActiveParticipants := 0
          currentMaxActiveParticipants := 0 } := by
  unfold initializeLightClientStore
  simp only [bind, Except.bind, pure, Except.pure, Base.ensure,
    LightClientError.requireFork, LightClientError.liftRoot, Except.mapError]
  constructor
  · intro h
    by_cases haltair : Fork.altair ≤ fork
    · simp only [haltair, ↓reduceIte] at h
      cases hval : isValidLightClientHeader config bootstrap.header with
      | error e => simp [hval] at h
      | ok okVal =>
        cases okVal with
        | false => simp [hval] at h
        | true =>
          simp only [hval, ↓reduceIte] at h
          cases hroot : SszType.hashTreeRoot bootstrap.header.beacon with
          | error e => simp [hroot] at h
          | ok headerRoot =>
            simp only [hroot] at h
            by_cases htrust : headerRoot = trustedBlockRoot
            · subst htrust
              simp only [↓reduceIte] at h
              cases hleaf : SszType.hashTreeRoot bootstrap.currentSyncCommittee with
              | error e => simp [hleaf] at h
              | ok leaf =>
                simp only [hleaf] at h
                cases hgi : currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork)
                    config bootstrap.header.beacon.slot with
                | error e => simp [hgi] at h
                | ok gindex =>
                  simp only [hgi] at h
                  cases hbr : isValidNormalizedMerkleBranch leaf
                      bootstrap.currentSyncCommitteeBranch.toList gindex
                      bootstrap.header.beacon.stateRoot with
                  | error e => simp [hbr] at h
                  | ok okBr =>
                    cases okBr with
                    | false => simp [hbr] at h
                    | true =>
                      simp only [hbr, ↓reduceIte, Except.ok.injEq] at h
                      exact ⟨haltair, rfl, rfl, leaf, gindex, rfl, rfl, hbr, h.symm⟩
            · simp [htrust] at h
    · simp [haltair] at h
  · rintro ⟨haltair, hval, hroot, leaf, gindex, hleaf, hgi, hbr, rfl⟩
    simp [haltair, hval, hroot, hleaf, hgi, hbr]

/-- Applying an update succeeds exactly when the fork has a light client and the periods fit. -/
theorem applyLightClientUpdate_eq_ok_iff {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} :
    -- Applying the update gives the store `after` exactly when the following hold.
    applyLightClientUpdate store update = .ok after ↔
      -- The fork is Altair or later, so it has a light client.
      .altair ≤ fork ∧
      -- A store that does not know the next committee needs the new finalized header in its period.
      (store.isNextSyncCommitteeKnown = false →
        computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot =
          computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot) ∧
      -- A store that knows the next committee needs the period after its own to fit in 64 bits.
      (store.isNextSyncCommitteeKnown = true →
        (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1 <
          2 ^ 64) ∧
      -- A store that knows the next committee moves a period on.
      let rotated := store.isNextSyncCommitteeKnown = true ∧
        -- It does so when the new header opens the next period.
        (computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot).toNat =
          (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1
      -- The new finalized header is newer when its slot is after that of the store's one.
      let newer := store.finalizedHeader.beacon.slot < update.finalizedHeader.beacon.slot
      -- The store keeps its other fields.
      after = { store with
        -- On a move, its next committee becomes its current one.
        currentSyncCommittee :=
          if rotated then store.nextSyncCommittee else store.currentSyncCommittee
        -- A store without a known next committee, or that moves on, takes the one of the update.
        nextSyncCommittee :=
          if store.isNextSyncCommitteeKnown = false ∨ rotated then update.nextSyncCommittee
          else store.nextSyncCommittee
        -- On a move, its current count of signers becomes the previous count.
        previousMaxActiveParticipants :=
          if rotated then store.currentMaxActiveParticipants
          else store.previousMaxActiveParticipants
        -- On a move, the current count starts at zero.
        currentMaxActiveParticipants := if rotated then 0 else store.currentMaxActiveParticipants
        -- A newer finalized header replaces the finalized header.
        finalizedHeader := if newer then update.finalizedHeader else store.finalizedHeader
        -- It also replaces the optimistic header if it is newer than that one.
        optimisticHeader :=
          if newer ∧ store.optimisticHeader.beacon.slot < update.finalizedHeader.beacon.slot then
            update.finalizedHeader
          else store.optimisticHeader } := by
  unfold applyLightClientUpdate
  simp only [bind, Except.bind, pure, Except.pure, Base.ensure,
    LightClientError.requireFork]
  by_cases altair : Fork.altair ≤ fork
  · -- Split on each condition of the definition, then read the store that each branch builds.
    by_cases same : computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot =
      computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot <;>
    by_cases next :
      (computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot).toNat =
        (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1 <;>
    by_cases fits :
      (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1 <
        2 ^ 64 <;>
    by_cases newer : store.finalizedHeader.beacon.slot < update.finalizedHeader.beacon.slot <;>
    by_cases later : store.optimisticHeader.beacon.slot < update.finalizedHeader.beacon.slot <;>
    cases known : store.isNextSyncCommitteeKnown <;>
    simp [altair, same, next, fits, newer, later] <;>
    exact eq_comm
  · simp [altair]

/-- A forced update succeeds exactly under the conditions below, and returns the store below. -/
theorem processLightClientStoreForceUpdate_eq_ok_iff
    {store after : LightClientStore preset fork} {currentSlot : Slot} :
    -- The forced update gives the store `after` exactly when the following hold.
    processLightClientStoreForceUpdate store currentSlot = .ok after ↔
      -- The timeout is the finalized slot of the store plus the update timeout of the preset.
      let timeout := store.finalizedHeader.beacon.slot.toNat + preset.UPDATE_TIMEOUT.toNat
      -- The fork is Altair or later, so it has a light client.
      .altair ≤ fork ∧
        -- The timeout fits in 64 bits.
        timeout < 2 ^ 64 ∧
        -- After the timeout, the store applies the best update that it kept, and then drops it.
        (∀ best, store.bestValidUpdate = some best → timeout < currentSlot.toNat →
          -- Applying the best update, with the finalized header below, gives a store `applied`.
          ∃ applied, applyLightClientUpdate store { best with
              -- Unless newer than the store's, its finalized header gives way to its attested one.
              finalizedHeader :=
                if store.finalizedHeader.beacon.slot < best.finalizedHeader.beacon.slot then
                  best.finalizedHeader
                else best.attestedHeader } = .ok applied ∧
            -- The store returned is `applied` with no best update.
            after = { applied with bestValidUpdate := none }) ∧
        -- A store with no best update, or not yet past the timeout, stays as it is.
        (store.bestValidUpdate = none ∨ currentSlot.toNat ≤ timeout → after = store) := by
  unfold processLightClientStoreForceUpdate
  simp only [bind, Except.bind, pure, Except.pure, Base.ensure,
    LightClientError.requireFork]
  by_cases altair : Fork.altair ≤ fork <;>
  by_cases fits : store.finalizedHeader.beacon.slot.toNat + preset.UPDATE_TIMEOUT.toNat < 2 ^ 64 <;>
  simp only [altair, fits, ↓reduceIte, true_and, false_and, reduceCtorEq]
  cases kept : store.bestValidUpdate with
  | none => simp [eq_comm]
  | some best =>
    by_cases due : store.finalizedHeader.beacon.slot.toNat + preset.UPDATE_TIMEOUT.toNat <
      currentSlot.toNat
    · -- The update applied is the best one, with its attested header unless it finalizes newer.
      have forced : (if best.finalizedHeader.beacon.slot ≤ store.finalizedHeader.beacon.slot then
          { best with finalizedHeader := best.attestedHeader } else best) =
          { best with finalizedHeader :=
            if store.finalizedHeader.beacon.slot < best.finalizedHeader.beacon.slot then
              best.finalizedHeader
            else best.attestedHeader } := by
        by_cases newer : store.finalizedHeader.beacon.slot < best.finalizedHeader.beacon.slot <;>
          simp [newer, UInt64.not_le.mpr, UInt64.not_lt.mp]
      simp only [gt_iff_lt, due, ↓reduceIte, forced, Option.some.injEq, forall_eq', true_implies,
        reduceCtorEq, Nat.not_le.mpr due, or_self, false_implies, and_true]
      cases applyLightClientUpdate store _ <;> simp [eq_comm]
    · simp [due, Nat.le_of_not_lt due, eq_comm]

/-- Processing an update checks it, then builds a store, and may apply the update to that store. -/
private theorem processLightClientUpdate_eq_bind {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root} :
    -- Processing the update is the run below.
    processLightClientUpdate config checks store update currentSlot genesisValidatorsRoot =
      -- It first checks the update.
      validateLightClientUpdate config checks store update currentSlot genesisValidatorsRoot >>=
        fun _ =>
          -- `active` counts the signers of the update.
          let active := update.syncAggregate.participants
          -- The store first becomes `kept`, with the fields below changed.
          let kept : LightClientStore preset fork := { store with
            -- It takes the update as best if it ranks above the kept one, or if none is kept.
            bestValidUpdate :=
              if store.bestValidUpdate.all (isBetterUpdate update ·) then some update
              else store.bestValidUpdate
            -- It also raises its count of signers.
            currentMaxActiveParticipants := max store.currentMaxActiveParticipants active.toUInt64
            -- It may move the optimistic header.
            optimisticHeader :=
              if max store.previousMaxActiveParticipants.toNat
                    (max store.currentMaxActiveParticipants.toNat active) / 2 < active ∧
                  store.optimisticHeader.beacon.slot < update.attestedHeader.beacon.slot then
                update.attestedHeader
              else store.optimisticHeader }
          -- Applying the update needs at least two thirds of the committee to sign it.
          if preset.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ active * 3 ∧
              -- It must also finalize a newer header.
              (store.finalizedHeader.beacon.slot < update.finalizedHeader.beacon.slot ∨
                -- Otherwise it must bring the first next committee.
                store.isNextSyncCommitteeKnown = false ∧ update.isSyncCommitteeUpdate = true ∧
                  -- That committee must come from a finality update.
                  update.isFinalityUpdate = true ∧
                  -- Its finalized header must then be in the period of its attested header.
                  computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot =
                    computeSyncCommitteePeriodAtSlot preset update.attestedHeader.beacon.slot) then
            -- Then the update is applied to `kept`, and the store drops its best update.
            applyLightClientUpdate kept update >>= fun applied =>
              pure { applied with bestValidUpdate := none }
          -- Otherwise the store is `kept`.
          else pure kept := by
  have small : update.syncAggregate.participants < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (SyncAggregate.participants_le _) (UInt64.toNat_lt _)
  unfold processLightClientUpdate
  congr 1
  funext
  -- The threshold is read in 64 bits, and the count of signers fits in them.
  have threshold (kept : LightClientStore preset fork) :
      kept.safetyThreshold.toNat = max kept.previousMaxActiveParticipants.toNat
        kept.currentMaxActiveParticipants.toNat / 2 := by
    simp [LightClientStore.safetyThreshold, UInt64.toNat_max, UInt64.toNat_div]
  have count : update.syncAggregate.participants.toUInt64.toNat =
      update.syncAggregate.participants := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt small]
  -- Split on the kept update and on the move of the optimistic header, then read both sides.
  cases kept : store.bestValidUpdate with
  | none =>
    simp only [Option.all_none, ↓reduceIte, threshold, UInt64.toNat_max, count]
    by_cases opt : max store.previousMaxActiveParticipants.toNat
          (max store.currentMaxActiveParticipants.toNat update.syncAggregate.participants) / 2 <
        update.syncAggregate.participants ∧
      store.optimisticHeader.beacon.slot < update.attestedHeader.beacon.slot <;>
    simp [opt, LightClientStore.isNextSyncCommitteeKnown, and_assoc]
  | some best =>
    by_cases better : isBetterUpdate update best = true <;>
    simp only [better, Option.all_some, ↓reduceIte, Bool.false_eq_true, threshold,
      UInt64.toNat_max, count] <;>
    by_cases opt : max store.previousMaxActiveParticipants.toNat
          (max store.currentMaxActiveParticipants.toNat update.syncAggregate.participants) / 2 <
        update.syncAggregate.participants ∧
      store.optimisticHeader.beacon.slot < update.attestedHeader.beacon.slot <;>
    simp [opt, kept, LightClientStore.isNextSyncCommitteeKnown, and_assoc]

/-- An update passes its checks only if the period after the store's fits in 64 bits. -/
private theorem validateLightClientUpdate_period_lt {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store accepts the update at the current slot.
    (valid : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    -- The store knows the next committee.
    (known : store.isNextSyncCommitteeKnown = true) :
    -- The period after that of the finalized slot of the store is below 2^64.
    (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1 <
      2 ^ 64 := by
  by_contra overflow
  unfold validateLightClientUpdate at valid
  simp [known, overflow, Base.bind_ok_iff, Base.ensure_ok_iff] at valid

/-- Processing an update succeeds exactly when it passes its checks and an applied update fits. -/
theorem processLightClientUpdate_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root} :
    -- Processing the update gives the store `after` exactly when the following hold.
    processLightClientUpdate config checks store update currentSlot genesisValidatorsRoot =
        .ok after ↔
      -- `period` gives the sync committee period of a slot.
      let period := computeSyncCommitteePeriodAtSlot preset
      -- `active` counts the signers of the update.
      let active := update.syncAggregate.participants
      -- `finalized` is the finalized header of the update.
      let finalized := update.finalizedHeader
      -- The attested header becomes the optimistic header under the two conditions below.
      let optimistic :=
        -- The signers exceed half the larger of the previous and current counts, rounded down.
        if max store.previousMaxActiveParticipants.toNat
              -- The current count here already includes the signers of the update.
              (max store.currentMaxActiveParticipants.toNat active) / 2 < active ∧
            -- The attested header is newer than the optimistic header.
            store.optimisticHeader.beacon.slot < update.attestedHeader.beacon.slot then
          update.attestedHeader
        -- Otherwise the optimistic header stays.
        else store.optimisticHeader
      -- The update finalizes a newer header when its finalized slot is after the store's.
      let newer := store.finalizedHeader.beacon.slot < finalized.beacon.slot
      -- Applying the update needs at least two thirds of the committee to sign it.
      let applied := preset.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ active * 3 ∧
        -- It must also finalize a newer header.
        (newer ∨
          -- Otherwise it must bring the first next committee.
          store.isNextSyncCommitteeKnown = false ∧ update.isSyncCommitteeUpdate = true ∧
          -- That committee must come from a finality update.
          update.isFinalityUpdate = true ∧
          -- Its finalized header must then be in the period of its attested header.
          period finalized.beacon.slot = period update.attestedHeader.beacon.slot)
      -- An applied update moves the store a period on if the store knows the next committee.
      let rotated := applied ∧ store.isNextSyncCommitteeKnown = true ∧
        -- The finalized header of the update must also open the next period.
        (period finalized.beacon.slot).toNat = (period store.finalizedHeader.beacon.slot).toNat + 1
      -- The current count of signers takes the signers of the update, if they are more.
      let current := max store.currentMaxActiveParticipants active.toUInt64
      -- The update passes its checks.
      validateLightClientUpdate config checks store update currentSlot genesisValidatorsRoot =
          .ok () ∧
        -- An applied update meets this part, which validation implies but which stays for callers.
        (applied →
          -- This case also has a store that does not know the next committee.
          store.isNextSyncCommitteeKnown = false →
          -- The finalized header of the update is then in the period of the store.
          period finalized.beacon.slot = period store.finalizedHeader.beacon.slot) ∧
        -- An applied update moves the headers, committees and counts as applying an update does.
        after = { store with
          -- An applied update with a newer finalized header replaces the finalized header.
          finalizedHeader := if applied ∧ newer then finalized else store.finalizedHeader
          -- On a move, the next committee becomes the current one.
          currentSyncCommittee :=
            if rotated then store.nextSyncCommittee else store.currentSyncCommittee
          -- On a move, or if applied to a store knowing none, the next committee is the update's.
          nextSyncCommittee :=
            if applied ∧ store.isNextSyncCommitteeKnown = false ∨ rotated then
              update.nextSyncCommittee
            else store.nextSyncCommittee
          -- The best update is chosen as below.
          bestValidUpdate :=
            -- An applied update leaves the store with no best update.
            if applied then none
            -- Otherwise it becomes the best if it ranks above the kept one, or if none is kept.
            else if store.bestValidUpdate.all (isBetterUpdate update ·) then some update
            -- Else the kept one stays.
            else store.bestValidUpdate
          -- An applied, newer finalized header replaces `optimistic` if its slot is later.
          optimisticHeader :=
            if applied ∧ newer ∧ optimistic.beacon.slot < finalized.beacon.slot then finalized
            else optimistic
          -- On a move, `current` becomes the previous count, and else the previous count stays.
          previousMaxActiveParticipants :=
            if rotated then current else store.previousMaxActiveParticipants
          -- On a move, the current count starts at zero, and else it is `current`.
          currentMaxActiveParticipants := if rotated then 0 else current } := by
  rw [processLightClientUpdate_eq_bind]
  cases valid : validateLightClientUpdate config checks store update currentSlot
    genesisValidatorsRoot with
  | error e => simp [bind, Except.bind]
  | ok u =>
    -- An update passes its checks only at a fork with a light client.
    have altair : Fork.altair ≤ fork := by
      unfold validateLightClientUpdate at valid
      obtain ⟨_, forked, -⟩ := Base.bind_ok_iff.mp valid
      by_cases h : Fork.altair ≤ fork
      · exact h
      · simp [LightClientError.requireFork, h] at forked
    simp only [Base.bind_ok_iff, true_and]
    split
    · -- An update that is applied passes the checks of applying it.
      rename_i applied
      simp only [applied, true_implies, true_and, and_true, Base.bind_ok_iff,
        applyLightClientUpdate_eq_ok_iff, altair, pure, Except.pure, Except.ok.injEq]
      constructor
      · rintro ⟨-, kept, ⟨fits, -, rfl⟩, rfl⟩
        exact ⟨fits, by simp [LightClientStore.isNextSyncCommitteeKnown]⟩
      · rintro ⟨fits, rfl⟩
        -- The checks already need the period after the store's to fit in 64 bits.
        have next := validateLightClientUpdate_period_lt valid
        exact ⟨(), _, ⟨fits, by simpa [LightClientStore.isNextSyncCommitteeKnown] using next, rfl⟩,
          by simp [LightClientStore.isNextSyncCommitteeKnown]⟩
    · rename_i kept
      simp only [kept, false_and, false_or, ↓reduceIte, false_implies, true_and, pure, Except.pure,
        Except.ok.injEq, exists_const]
      exact eq_comm

end Steps

section Order

variable {preset : Preset} {fork : Fork}

/-- One boolean step of the ranking, as a number: `1` for `true`, `0` for `false`. -/
def boolKey (b : Bool) : Nat := if b then 1 else 0

/-- The ranking key of an update, in the order of the comparison.

A higher key ranks first, so the numeric form reverses the two slots. -/
def updateRank (update : LightClientUpdate preset fork) : List Nat :=
  let period := computeSyncCommitteePeriodAtSlot preset
  let active := update.syncAggregate.participants
  let supermajority := active * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2
  [boolKey supermajority,
    if supermajority then 0 else active,
    boolKey (update.isSyncCommitteeUpdate &&
      period update.attestedHeader.beacon.slot == period update.signatureSlot),
    boolKey update.isFinalityUpdate,
    boolKey (update.isFinalityUpdate &&
      period update.finalizedHeader.beacon.slot == period update.attestedHeader.beacon.slot),
    active,
    (2 ^ 64 - 1) - update.attestedHeader.beacon.slot.toNat,
    (2 ^ 64 - 1) - update.signatureSlot.toNat]

/-- Two updates of equal rank, even at different forks, have the same attested and signature slots.

The last two keys of the rank reverse the two slots, and a slot is below `2^64`. -/
theorem LightClientUpdate.slots_eq_of_updateRank_eq {pre post : Fork}
    {first : LightClientUpdate preset pre} {second : LightClientUpdate preset post}
    (same : updateRank first = updateRank second) :
    first.attestedHeader.beacon.slot = second.attestedHeader.beacon.slot ∧
      first.signatureSlot = second.signatureSlot := by
  simp only [updateRank, List.cons.injEq] at same
  -- The seventh and eighth keys are those of the attested slot and the signature slot.
  obtain ⟨-, -, -, -, -, -, attested, signature, -⟩ := same
  have firstAttested := first.attestedHeader.beacon.slot.toNat_lt
  have secondAttested := second.attestedHeader.beacon.slot.toNat_lt
  have firstSignature := first.signatureSlot.toNat_lt
  have secondSignature := second.signatureSlot.toNat_lt
  exact ⟨UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega)⟩

/-- One step of the tiebreaker: a larger natural key wins, else the tail decides. -/
private theorem step_nat (a b : Nat) (tail : Bool) {xs ys : List Nat}
    (htail : tail = true ↔ ys < xs) :
    (if a ≠ b then decide (a > b) else tail) = true ↔ b :: ys < a :: xs := by
  by_cases hab : a = b
  · subst hab
    simp [htail]
  · simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte, gt_iff_lt, decide_eq_true_eq,
      List.cons_lt_cons_iff, Ne.symm hab, false_and, or_false]

/-- One boolean step of the tiebreaker: `true` beats `false`, else the tail decides. -/
private theorem step_bool (a b tail : Bool) {xs ys : List Nat}
    (htail : tail = true ↔ ys < xs) :
    (if a ≠ b then a else tail) = true ↔ boolKey b :: ys < boolKey a :: xs := by
  cases a <;> cases b <;> simp [boolKey, List.cons_lt_cons_iff, htail]

/-- One slot step of the tiebreaker: an earlier slot wins, else the tail decides. -/
private theorem step_slot (a b : Slot) (tail : Bool) {xs ys : List Nat}
    (htail : tail = true ↔ ys < xs) :
    (if a ≠ b then decide (a < b) else tail) = true ↔
      ((2 ^ 64 - 1) - b.toNat) :: ys < ((2 ^ 64 - 1) - a.toNat) :: xs := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  by_cases hab : a = b
  · subst hab
    simp [htail]
  · have hnat : a.toNat ≠ b.toNat := fun h => hab (UInt64.toNat_inj.mp h)
    have hsub : (2 ^ 64 - 1) - b.toNat ≠ (2 ^ 64 - 1) - a.toNat := by omega
    simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte, UInt64.lt_iff_toNat_lt,
      decide_eq_true_eq, List.cons_lt_cons_iff, hsub, false_and, or_false]
    omega

/-- The final slot comparison, with nothing after it. -/
private theorem last_slot (a b : Slot) :
    decide (a < b) = true ↔
      [(2 ^ 64 - 1) - b.toNat] < [(2 ^ 64 - 1) - a.toNat] := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, decide_eq_true_eq, List.cons_lt_cons_iff, and_false,
    or_false, List.not_lt_nil]
  omega

/-- The tiebreaker after finality: signers, attested slot, then signature slot. -/
private def tiebreakTail (na no : Nat) (asn aso ssn sso : Slot) : Bool :=
  if na ≠ no then decide (na > no)
  else if asn ≠ aso then decide (asn < aso)
  else decide (ssn < sso)

private theorem tiebreakTail_eq_lt (na no : Nat) (asn aso ssn sso : Slot) :
    tiebreakTail na no asn aso ssn sso = true ↔
      [no, (2 ^ 64 - 1) - aso.toNat, (2 ^ 64 - 1) - sso.toNat] <
        [na, (2 ^ 64 - 1) - asn.toNat, (2 ^ 64 - 1) - ssn.toNat] :=
  step_nat na no _ (step_slot asn aso _ (last_slot ssn sso))

/-- The comparison of two updates, written on their projected fields. -/
private def betterFields (maxActive na no : Nat) (rn ro fn fo cfn cfo : Bool)
    (asn aso ssn sso : Slot) : Bool :=
  let sn := na * 3 ≥ maxActive * 2
  let so := no * 3 ≥ maxActive * 2
  if sn ≠ so then decide sn
  else if (!decide sn) = true ∧ na ≠ no then decide (na > no)
  else if rn ≠ ro then rn
  else if fn ≠ fo then fn
  else if fn = true then
    if cfn ≠ cfo then cfn
    else tiebreakTail na no asn aso ssn sso
  else tiebreakTail na no asn aso ssn sso

/-- The ranking key of the projected fields, in the order of the comparison. -/
private def fieldRank (maxActive active : Nat) (relevant finality committee : Bool)
    (attested signature : Slot) : List Nat :=
  let supermajority := active * 3 ≥ maxActive * 2
  [boolKey supermajority, if supermajority then 0 else active, boolKey relevant,
    boolKey finality, boolKey (finality && committee), active,
    (2 ^ 64 - 1) - attested.toNat, (2 ^ 64 - 1) - signature.toNat]

private theorem betterFields_eq_lt (maxActive na no : Nat) (rn ro fn fo cfn cfo : Bool)
    (asn aso ssn sso : Slot) :
    betterFields maxActive na no rn ro fn fo cfn cfo asn aso ssn sso = true ↔
      fieldRank maxActive no ro fo cfo aso sso < fieldRank maxActive na rn fn cfn asn ssn := by
  unfold betterFields fieldRank
  have hfin :
      (if fn ≠ fo then fn
        else if fn = true then
          if cfn ≠ cfo then cfn else tiebreakTail na no asn aso ssn sso
        else tiebreakTail na no asn aso ssn sso) = true ↔
      [boolKey fo, boolKey (fo && cfo), no,
          (2 ^ 64 - 1) - aso.toNat, (2 ^ 64 - 1) - sso.toNat] <
        [boolKey fn, boolKey (fn && cfn), na,
          (2 ^ 64 - 1) - asn.toNat, (2 ^ 64 - 1) - ssn.toNat] := by
    cases fn <;> cases fo
    · simpa [boolKey, List.cons_lt_cons_iff] using tiebreakTail_eq_lt na no asn aso ssn sso
    · simp [boolKey, List.cons_lt_cons_iff]
    · simp [boolKey, List.cons_lt_cons_iff]
    · simpa [boolKey, List.cons_lt_cons_iff] using
        step_bool cfn cfo _ (tiebreakTail_eq_lt na no asn aso ssn sso)
  have hrel := step_bool rn ro _ hfin
  by_cases hsn : na * 3 ≥ maxActive * 2 <;> by_cases hso : no * 3 ≥ maxActive * 2
  · simpa [hsn, hso, boolKey, List.cons_lt_cons_iff] using hrel
  · simp [hsn, hso, boolKey, List.cons_lt_cons_iff]
  · simp [hsn, hso, boolKey, List.cons_lt_cons_iff]
  · simpa [hsn, hso, boolKey, List.cons_lt_cons_iff] using step_nat na no _ hrel

/-- A new update ranks above an old one exactly when its ranking key is greater. -/
theorem isBetterUpdate_eq_rank_lt (newUpdate oldUpdate : LightClientUpdate preset fork) :
    isBetterUpdate newUpdate oldUpdate = true ↔
      updateRank oldUpdate < updateRank newUpdate := by
  simpa only [isBetterUpdate, Id.run, Bind.bind, Pure.pure, updateRank, betterFields,
    tiebreakTail, fieldRank] using
    betterFields_eq_lt preset.SYNC_COMMITTEE_SIZE.toNat
      newUpdate.syncAggregate.participants oldUpdate.syncAggregate.participants
      (newUpdate.isSyncCommitteeUpdate &&
        computeSyncCommitteePeriodAtSlot preset newUpdate.attestedHeader.beacon.slot ==
          computeSyncCommitteePeriodAtSlot preset newUpdate.signatureSlot)
      (oldUpdate.isSyncCommitteeUpdate &&
        computeSyncCommitteePeriodAtSlot preset oldUpdate.attestedHeader.beacon.slot ==
          computeSyncCommitteePeriodAtSlot preset oldUpdate.signatureSlot)
      newUpdate.isFinalityUpdate oldUpdate.isFinalityUpdate
      (computeSyncCommitteePeriodAtSlot preset newUpdate.finalizedHeader.beacon.slot ==
        computeSyncCommitteePeriodAtSlot preset newUpdate.attestedHeader.beacon.slot)
      (computeSyncCommitteePeriodAtSlot preset oldUpdate.finalizedHeader.beacon.slot ==
        computeSyncCommitteePeriodAtSlot preset oldUpdate.attestedHeader.beacon.slot)
      newUpdate.attestedHeader.beacon.slot oldUpdate.attestedHeader.beacon.slot
      newUpdate.signatureSlot oldUpdate.signatureSlot

/-- An update never ranks above one that ranks above it. -/
theorem isBetterUpdate_asymm (a b : LightClientUpdate preset fork)
    (better : isBetterUpdate a b = true) :
    isBetterUpdate b a = false := by
  have hab := (isBetterUpdate_eq_rank_lt a b).mp better
  apply Bool.eq_false_iff.mpr
  intro hba
  exact List.lt_irrefl _ (List.lt_trans hab ((isBetterUpdate_eq_rank_lt b a).mp hba))

/-- An update that ranks above a second, which ranks above a third, ranks above the third. -/
theorem isBetterUpdate_trans {a b c : LightClientUpdate preset fork}
    (ab : isBetterUpdate a b = true) (bc : isBetterUpdate b c = true) :
    isBetterUpdate a c = true :=
  (isBetterUpdate_eq_rank_lt a c).mpr
    (List.lt_trans ((isBetterUpdate_eq_rank_lt b c).mp bc) ((isBetterUpdate_eq_rank_lt a b).mp ab))

/-- Not ranking above another update is transitive. -/
theorem isBetterUpdate_false_trans {a b c : LightClientUpdate preset fork}
    (ab : isBetterUpdate a b = false) (bc : isBetterUpdate b c = false) :
    isBetterUpdate a c = false := by
  apply Bool.eq_false_iff.mpr
  intro ac
  have hab : ¬ updateRank b < updateRank a :=
    fun h => Bool.eq_false_iff.mp ab ((isBetterUpdate_eq_rank_lt a b).mpr h)
  have hbc : ¬ updateRank c < updateRank b :=
    fun h => Bool.eq_false_iff.mp bc ((isBetterUpdate_eq_rank_lt b c).mpr h)
  exact List.not_lt.mpr (List.le_trans (List.not_lt.mp hab) (List.not_lt.mp hbc))
    ((isBetterUpdate_eq_rank_lt a c).mp ac)

/-- An earlier signature in the same sync committee period ranks above a later one.

The two updates match in every other field. -/
theorem isBetterUpdate_of_signatureSlot_lt {update : LightClientUpdate preset fork}
    {later : Slot} (earlier : update.signatureSlot < later)
    (samePeriod :
      computeSyncCommitteePeriodAtSlot preset update.signatureSlot =
        computeSyncCommitteePeriodAtSlot preset later) :
    isBetterUpdate update { update with signatureSlot := later } = true := by
  rw [isBetterUpdate_eq_rank_lt]
  have hlt := (last_slot update.signatureSlot later).mp (decide_eq_true earlier)
  simpa [updateRank, LightClientUpdate.isSyncCommitteeUpdate, LightClientUpdate.isFinalityUpdate,
    samePeriod, List.cons_lt_cons_iff] using hlt

/-- For an optimistic update, an earlier signature slot always ranks above a later one. -/
theorem LightClientOptimisticUpdate.isBetterUpdate_of_signatureSlot_lt
    {update : LightClientOptimisticUpdate preset fork} {later : Slot}
    (earlier : update.signatureSlot < later) :
    isBetterUpdate update.toUpdate { update with signatureSlot := later }.toUpdate = true := by
  rw [isBetterUpdate_eq_rank_lt]
  have hlt := (last_slot update.signatureSlot later).mp (decide_eq_true earlier)
  have hno : ({ update with signatureSlot := later }.toUpdate).isSyncCommitteeUpdate = false := by
    simp [LightClientOptimisticUpdate.toUpdate, LightClientUpdate.isSyncCommitteeUpdate]
  have hno' : update.toUpdate.isSyncCommitteeUpdate = false := by
    simp [LightClientOptimisticUpdate.toUpdate, LightClientUpdate.isSyncCommitteeUpdate]
  rw [updateRank, updateRank, hno, hno']
  simpa [LightClientOptimisticUpdate.toUpdate, LightClientUpdate.isFinalityUpdate,
    List.cons_lt_cons_iff] using hlt

/-- Neither the processed update nor the old best update ranks above a kept best valid update. -/
theorem processLightClientUpdate_bestValidUpdate {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update best : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store processes the update, at the current slot, into the store `after`.
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after)
    -- The new store keeps `best` as its best valid update.
    (kept : after.bestValidUpdate = some best) :
    -- The processed update does not rank above it.
    isBetterUpdate update best = false ∧
      -- The old best valid update, if any, does not rank above it either.
      ∀ previous, store.bestValidUpdate = some previous →
        isBetterUpdate previous best = false := by
  obtain ⟨-, -, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp computed
  -- A kept update is the new update when it ranks above the old one, else the old one.
  dsimp only at kept
  split at kept
  · cases kept
  cases held : store.bestValidUpdate with
  | none =>
    simp only [held, Option.all_none, ↓reduceIte, Option.some.injEq] at kept
    subst kept
    exact ⟨isBetterUpdate_self _, fun _ none => by cases none⟩
  | some old =>
    by_cases better : isBetterUpdate update old = true
    · simp only [held, Option.all_some, better, ↓reduceIte, Option.some.injEq] at kept
      subst kept
      refine ⟨isBetterUpdate_self _, fun _ previous => ?_⟩
      cases previous
      exact isBetterUpdate_asymm update old better
    · simp only [held, Option.all_some, better, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at kept
      subst kept
      refine ⟨Bool.eq_false_iff.mpr better, fun _ previous => ?_⟩
      cases previous
      exact isBetterUpdate_self old

end Order

section Slots

variable {preset : Preset} {fork : Fork}

/-- A new store starts with one header as both its finalized and its optimistic header.

That header is the header of the bootstrap. -/
theorem initializeLightClientStore_headers {config : Config} {trustedBlockRoot : Root}
    {bootstrap : LightClientBootstrap preset fork} {store : LightClientStore preset fork}
    (computed : initializeLightClientStore config trustedBlockRoot bootstrap = .ok store) :
    store.finalizedHeader = bootstrap.header ∧ store.optimisticHeader = bootstrap.header := by
  unfold initializeLightClientStore at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact ⟨rfl, rfl⟩)

/-- Applying an update never moves either slot back.

It keeps a finalized slot at or below the optimistic slot when it starts there. -/
private theorem applyLightClientUpdate_slots {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork}
    (computed : applyLightClientUpdate store update = .ok after) :
    store.finalizedHeader.beacon.slot ≤ after.finalizedHeader.beacon.slot ∧
      store.optimisticHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot ∧
      (store.finalizedHeader.beacon.slot ≤ store.optimisticHeader.beacon.slot →
        after.finalizedHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot) := by
  obtain ⟨-, -, -, rfl⟩ := applyLightClientUpdate_eq_ok_iff.mp computed
  -- Each header either stays or moves to a newer finalized header.
  clear computed
  dsimp only
  refine ⟨?_, ?_, fun _ => ?_⟩ <;> (repeat' split) <;>
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at * <;> omega

/-- Processing an update never moves either slot back. -/
private theorem processLightClientUpdate_slots {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store processes the update, at the current slot, into the store `after`.
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    -- The finalized slot does not move back.
    store.finalizedHeader.beacon.slot ≤ after.finalizedHeader.beacon.slot ∧
      -- The optimistic slot does not move back.
      store.optimisticHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot ∧
      -- A finalized slot at or below the optimistic slot stays so.
      (store.finalizedHeader.beacon.slot ≤ store.optimisticHeader.beacon.slot →
        after.finalizedHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot) := by
  obtain ⟨-, -, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp computed
  -- The optimistic header moves only to a newer attested or finalized header.
  clear computed
  dsimp only
  refine ⟨?_, ?_, fun _ => ?_⟩ <;> (repeat' split) <;>
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at * <;> omega

/-- A forced update never moves either slot back.

It keeps a finalized slot at or below the optimistic slot when it starts there. -/
private theorem processLightClientStoreForceUpdate_slots
    {store after : LightClientStore preset fork} {currentSlot : Slot}
    (computed : processLightClientStoreForceUpdate store currentSlot = .ok after) :
    store.finalizedHeader.beacon.slot ≤ after.finalizedHeader.beacon.slot ∧
      store.optimisticHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot ∧
      (store.finalizedHeader.beacon.slot ≤ store.optimisticHeader.beacon.slot →
        after.finalizedHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot) := by
  obtain ⟨-, -, forced, kept⟩ := processLightClientStoreForceUpdate_eq_ok_iff.mp computed
  -- The store either stays, or applies its best update and drops it.
  cases held : store.bestValidUpdate with
  | none => obtain rfl := kept (.inl held); exact ⟨by simp, by simp, id⟩
  | some best =>
    by_cases due : store.finalizedHeader.beacon.slot.toNat + preset.UPDATE_TIMEOUT.toNat <
        currentSlot.toNat
    · obtain ⟨applied, applying, rfl⟩ := forced best held due
      exact applyLightClientUpdate_slots (after := applied) applying
    · obtain rfl := kept (.inr (Nat.le_of_not_lt due)); exact ⟨by simp, by simp, id⟩

/-- Applying an update never moves the finalized slot back. -/
theorem applyLightClientUpdate_finalizedSlot_le {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork}
    (computed : applyLightClientUpdate store update = .ok after) :
    store.finalizedHeader.beacon.slot ≤ after.finalizedHeader.beacon.slot :=
  (applyLightClientUpdate_slots computed).1

/-- Applying an update never moves the optimistic slot back. -/
theorem applyLightClientUpdate_optimisticSlot_le {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork}
    (computed : applyLightClientUpdate store update = .ok after) :
    store.optimisticHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot :=
  (applyLightClientUpdate_slots computed).2.1

/-- Applying an update keeps a finalized slot at or below the optimistic slot. -/
theorem applyLightClientUpdate_slot_order {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork}
    (computed : applyLightClientUpdate store update = .ok after)
    (ordered : store.finalizedHeader.beacon.slot ≤ store.optimisticHeader.beacon.slot) :
    after.finalizedHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot :=
  (applyLightClientUpdate_slots computed).2.2 ordered

/-- Processing an update never moves the finalized slot back. -/
theorem processLightClientUpdate_finalizedSlot_le {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    store.finalizedHeader.beacon.slot ≤ after.finalizedHeader.beacon.slot :=
  (processLightClientUpdate_slots computed).1

/-- Processing an update never moves the optimistic slot back. -/
theorem processLightClientUpdate_optimisticSlot_le {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    store.optimisticHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot :=
  (processLightClientUpdate_slots computed).2.1

/-- Processing an update keeps a finalized slot at or below the optimistic slot. -/
theorem processLightClientUpdate_slot_order {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after)
    (ordered : store.finalizedHeader.beacon.slot ≤ store.optimisticHeader.beacon.slot) :
    after.finalizedHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot :=
  (processLightClientUpdate_slots computed).2.2 ordered

/-- A forced update never moves the finalized slot back. -/
theorem processLightClientStoreForceUpdate_finalizedSlot_le
    {store after : LightClientStore preset fork} {currentSlot : Slot}
    (computed : processLightClientStoreForceUpdate store currentSlot = .ok after) :
    store.finalizedHeader.beacon.slot ≤ after.finalizedHeader.beacon.slot :=
  (processLightClientStoreForceUpdate_slots computed).1

/-- A forced update never moves the optimistic slot back. -/
theorem processLightClientStoreForceUpdate_optimisticSlot_le
    {store after : LightClientStore preset fork} {currentSlot : Slot}
    (computed : processLightClientStoreForceUpdate store currentSlot = .ok after) :
    store.optimisticHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot :=
  (processLightClientStoreForceUpdate_slots computed).2.1

/-- A forced update keeps a finalized slot at or below the optimistic slot. -/
theorem processLightClientStoreForceUpdate_slot_order
    {store after : LightClientStore preset fork} {currentSlot : Slot}
    (computed : processLightClientStoreForceUpdate store currentSlot = .ok after)
    (ordered : store.finalizedHeader.beacon.slot ≤ store.optimisticHeader.beacon.slot) :
    after.finalizedHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot :=
  (processLightClientStoreForceUpdate_slots computed).2.2 ordered

end Slots

section Headers

variable {preset : Preset} {fork : Fork}

/-- After an update, both headers and both counts of signers take the values of the protocol. -/
private theorem processLightClientUpdate_fields {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store processes the update, at the current slot, into the store `after`.
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    -- `active` counts the signers of the update.
    let active := update.syncAggregate.participants
    -- The current count first takes the signers of the update, if they are more.
    let current := max store.currentMaxActiveParticipants.toNat active
    -- The optimistic header becomes the attested header under the two conditions below.
    let optimistic :=
      -- The signers exceed half the larger of the previous and current counts, rounded down.
      if active > max store.previousMaxActiveParticipants.toNat current / 2 ∧
          -- The attested header is newer than the optimistic header.
          update.attestedHeader.beacon.slot > store.optimisticHeader.beacon.slot then
        update.attestedHeader
      -- Otherwise the optimistic header stays.
      else store.optimisticHeader
    -- `finalized` is the finalized header of the update.
    let finalized := update.finalizedHeader
    -- With two thirds of the committee, a newer finalized header replaces the finalized header.
    let newer := active * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2 ∧
      finalized.beacon.slot > store.finalizedHeader.beacon.slot
    -- If it opens the next period while the next committee is known, the counts move back a period.
    let rotated := newer ∧ store.isNextSyncCommitteeKnown = true ∧
      (computeSyncCommitteePeriodAtSlot preset finalized.beacon.slot).toNat =
        (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1
    -- The finalized header becomes `finalized` when `newer` holds, and else stays.
    after.finalizedHeader = (if newer then finalized else store.finalizedHeader) ∧
      -- A newer finalized header also replaces the optimistic header if it is newer than that one.
      after.optimisticHeader =
        (if newer ∧ finalized.beacon.slot > optimistic.beacon.slot then finalized
          else optimistic) ∧
      -- On a move, the current count starts at zero, and else it is `current`.
      after.currentMaxActiveParticipants.toNat = (if rotated then 0 else current) ∧
      -- On a move, `current` becomes the previous count, and else the previous count stays.
      after.previousMaxActiveParticipants.toNat =
        (if rotated then current else store.previousMaxActiveParticipants.toNat) := by
  have small : update.syncAggregate.participants < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (SyncAggregate.participants_le _) (UInt64.toNat_lt _)
  have count : update.syncAggregate.participants.toUInt64.toNat =
      update.syncAggregate.participants := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt small]
  obtain ⟨-, -, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp computed
  -- An applied update with a known next committee finalizes a newer header.
  dsimp only
  simp only [gt_iff_lt, ge_iff_le, UInt64.toNat_max, count, apply_ite UInt64.toNat,
    UInt64.toNat_zero]
  clear computed
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> simp_all [← UInt64.not_le]

/-- After an update, the optimistic header is the attested one if more than the threshold signed. -/
theorem processLightClientUpdate_optimisticHeader {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store processes the update, at the current slot, into the store `after`.
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    -- `active` counts the signers of the update.
    let active := update.syncAggregate.participants
    -- The attested header becomes the optimistic header under the two conditions below.
    let optimistic :=
      -- The signers exceed half the larger of the previous and current counts, rounded down.
      if active > max store.previousMaxActiveParticipants.toNat
            -- The current count has first taken the signers of the update, if they are more.
            (max store.currentMaxActiveParticipants.toNat active) / 2 ∧
          -- The attested header must also be newer than the optimistic header.
          update.attestedHeader.beacon.slot > store.optimisticHeader.beacon.slot then
        update.attestedHeader
      -- Otherwise the optimistic header stays.
      else store.optimisticHeader
    -- A newer finalized header of the update may then replace `optimistic`.
    after.optimisticHeader =
      -- That needs at least two thirds of the committee.
      if active * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2 ∧
          -- The finalized header of the update must be newer than that of the store.
          update.finalizedHeader.beacon.slot > store.finalizedHeader.beacon.slot ∧
          -- It must also be newer still than `optimistic`.
          update.finalizedHeader.beacon.slot > optimistic.beacon.slot then
        update.finalizedHeader
      -- Otherwise the optimistic header is `optimistic`.
      else optimistic := by
  have fields := (processLightClientUpdate_fields computed).2.1
  simp only [and_assoc] at fields
  exact fields

/-- After an update, the finalized header is its finalized header if that is newer and signed. -/
theorem processLightClientUpdate_finalizedHeader {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store processes the update, at the current slot, into the store `after`.
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    -- The new finalized header is the following one.
    after.finalizedHeader =
      -- When two thirds of the committee signed the update.
      if update.syncAggregate.participants * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2 ∧
          -- And the finalized header of the update is at a later slot than the one of the store.
          update.finalizedHeader.beacon.slot > store.finalizedHeader.beacon.slot then
        -- The new finalized header is then the one of the update.
        update.finalizedHeader
      -- Otherwise the finalized header stays.
      else store.finalizedHeader :=
  (processLightClientUpdate_fields computed).1

/-- How processing an update moves the two counts of signers of the store. -/
theorem processLightClientUpdate_maxActiveParticipants {config : Config}
    {checks : SignatureChecks} {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store processes the update, at the current slot, into the store `after`.
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    -- The count of signers of the update.
    let active := update.syncAggregate.participants
    -- The larger of the current count of the store and the count of signers of the update.
    let current := max store.currentMaxActiveParticipants.toNat active
    -- The counts move back a period when two thirds of the committee signed.
    let rotated := active * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2 ∧
      -- And the finalized header of the update is at a later slot than the one of the store.
      update.finalizedHeader.beacon.slot > store.finalizedHeader.beacon.slot ∧
      -- And the store knows the next committee.
      store.isNextSyncCommitteeKnown = true ∧
      -- And that header falls in the period after the one of the store.
      (computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot).toNat =
        (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1
    -- The new current count is zero when the counts move back, and the larger count otherwise.
    after.currentMaxActiveParticipants.toNat = (if rotated then 0 else current) ∧
      -- The new previous count is the larger count when they move back, and stays otherwise.
      after.previousMaxActiveParticipants.toNat =
        (if rotated then current else store.previousMaxActiveParticipants.toNat) := by
  have fields := (processLightClientUpdate_fields computed).2.2
  simp only [and_assoc] at fields
  exact fields

end Headers

section Checks

variable {preset : Preset} {fork : Fork}

/-- An update passes its checks against a store exactly when each check of the protocol holds. -/
theorem validateLightClientUpdate_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root} :
    -- The update passes its checks exactly when all of the following hold.
    validateLightClientUpdate config checks store update currentSlot genesisValidatorsRoot =
        .ok () ↔
      -- The fork has a light client.
      .altair ≤ fork ∧
      -- Enough bits of the aggregate are set.
      preset.MIN_SYNC_COMMITTEE_PARTICIPANTS.toNat ≤ update.syncAggregate.participants ∧
      -- The attested header is valid.
      isValidLightClientHeader config update.attestedHeader = .ok true ∧
      -- The signature slot is at most the current slot and after the attested slot.
      update.signatureSlot ≤ currentSlot ∧
      update.attestedHeader.beacon.slot < update.signatureSlot ∧
      -- The finalized slot is at most the attested slot.
      update.finalizedHeader.beacon.slot ≤ update.attestedHeader.beacon.slot ∧
      -- If the store knows a next committee, the period after its own fits in 64 bits.
      (store.isNextSyncCommitteeKnown = true →
        -- The period after the store's fits in 64 bits, as the relevance check below implies.
        (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1 <
          2 ^ 64) ∧
      -- The signature period is the period of the store.
      (computeSyncCommitteePeriodAtSlot preset update.signatureSlot =
          computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot ∨
        -- If the store knows a next committee, the signature period can also be the next period.
        store.isNextSyncCommitteeKnown = true ∧
          (computeSyncCommitteePeriodAtSlot preset update.signatureSlot).toNat =
            (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1) ∧
      -- The attested slot is after the finalized slot of the store.
      (store.finalizedHeader.beacon.slot < update.attestedHeader.beacon.slot ∨
        -- Or the update brings a next committee: the store has none and the update carries one.
        store.isNextSyncCommitteeKnown = false ∧ update.isSyncCommitteeUpdate = true ∧
          -- Its attested slot must also be in the period of the store.
          computeSyncCommitteePeriodAtSlot preset update.attestedHeader.beacon.slot =
            computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot) ∧
      -- The finality check passes.
      validateFinality config update = .ok () ∧
      -- An update without a committee branch carries the zero committee.
      (update.isSyncCommitteeUpdate = false →
        update.nextSyncCommittee = SyncCommittee.empty preset) ∧
      -- An update with a committee branch meets the two checks below.
      (update.isSyncCommitteeUpdate = true →
        -- A carried committee from an attested slot in the store's period equals a known next one.
        (store.isNextSyncCommitteeKnown = true →
          computeSyncCommitteePeriodAtSlot preset update.attestedHeader.beacon.slot =
            computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot →
          update.nextSyncCommittee = store.nextSyncCommittee) ∧
        -- An update with a committee branch passes its branch check.
        validateNextSyncCommitteeBranch config update = .ok ()) ∧
      -- The signing root of the attested header can be computed.
      ∃ signingRoot, syncCommitteeSigningRoot config update genesisValidatorsRoot =
          .ok signingRoot ∧
        -- The signature check accepts the aggregate signature on that signing root.
        checks.fastAggregateVerify
          -- It takes the keys of the signing members of the committee of the signature period.
          ((store.signatureCommittee update).participantKeys
            update.syncAggregate.syncCommitteeBits)
          (bytesOfVector signingRoot) update.syncAggregate.syncCommitteeSignature = true := by
  -- A check returns the unit value, so a check that passes returns exactly that value.
  have unit {P : Unit → Prop} : (∃ u, P u) ↔ P () := ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩
  unfold validateLightClientUpdate
  cases store.isNextSyncCommitteeKnown <;> cases update.isSyncCommitteeUpdate <;>
    simp [LightClientError.requireFork, Base.bind_ok_iff, Base.ensure_ok_iff, unit,
      and_assoc]
  -- A store that knows the next committee also checks the committee in its own period.
  intros
  split <;> rename_i same <;> simp [same, Base.bind_ok_iff, Base.ensure_ok_iff, unit]

/-- Processing an update and validating it succeed together, or fail with the same error. -/
theorem map_processLightClientUpdate_eq_validateLightClientUpdate
    (config : Config) (checks : SignatureChecks) (store : LightClientStore preset fork)
    (update : LightClientUpdate preset fork) (currentSlot : Slot) (genesisValidatorsRoot : Root) :
    (fun _ => ()) <$> processLightClientUpdate config checks store update currentSlot
        genesisValidatorsRoot =
      validateLightClientUpdate config checks store update currentSlot genesisValidatorsRoot := by
  cases valid : validateLightClientUpdate config checks store update currentSlot
    genesisValidatorsRoot with
  | error e =>
    rw [processLightClientUpdate_eq_bind, valid]
    rfl
  | ok u =>
    cases u
    -- Only an applied update with an unknown next committee still needs a period check.
    refine map_ok_iff.mpr ⟨_, processLightClientUpdate_eq_ok_iff.mpr ⟨valid, ?_, rfl⟩, rfl⟩
    intro applied unknown
    obtain ⟨_, _, _, _, signed, finalized, _, signaturePeriod, relevant, _⟩ :=
      validateLightClientUpdate_eq_ok_iff.mp valid
    -- The signature is in the period of the store, so the attested header is no later.
    have same := signaturePeriod.resolve_right fun next => by simp [unknown] at next
    have upper :=
      computeSyncCommitteePeriodAtSlot_le_of_le (preset := preset) (UInt64.le_of_lt signed)
    rw [same] at upper
    apply UInt64.le_antisymm
      (UInt64.le_trans (computeSyncCommitteePeriodAtSlot_le_of_le finalized) upper)
    -- The finalized header of an applied update is also no earlier than the period of the store.
    rcases applied.2 with newer | learning
    · exact computeSyncCommitteePeriodAtSlot_le_of_le (UInt64.le_of_lt newer)
    -- An update that supplies the first next committee has both headers in the same period.
    · rw [learning.2.2.2]
      rcases relevant with later | committee
      · exact computeSyncCommitteePeriodAtSlot_le_of_le (UInt64.le_of_lt later)
      · exact UInt64.le_of_eq committee.2.2.symm

end Checks

end EthLib.Consensus
