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

/-- Applying an update succeeds exactly when the fork has a light client and the periods fit. -/
theorem applyLightClientUpdate_eq_ok_iff {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} :
    applyLightClientUpdate store update = .ok after ↔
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
      --
      -- It does so when the new header opens the next period.
      let rotated := store.isNextSyncCommitteeKnown = true ∧
        (computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot).toNat =
          (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1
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

/-- A forced update fails at a fork without a light client, or when its timeout overflows 64 bits.

Past the timeout, it also fails when applying the best update fails. -/
theorem processLightClientStoreForceUpdate_eq_ok_iff
    {store after : LightClientStore preset fork} {currentSlot : Slot} :
    processLightClientStoreForceUpdate store currentSlot = .ok after ↔
      -- The timeout is the finalized slot of the store plus the update timeout of the preset.
      let timeout := store.finalizedHeader.beacon.slot.toNat + preset.UPDATE_TIMEOUT.toNat
      .altair ≤ fork ∧ timeout < 2 ^ 64 ∧
        -- After the timeout, the store applies the best update that it kept, and then drops it.
        (∀ best, store.bestValidUpdate = some best → timeout < currentSlot.toNat →
          -- Its attested header replaces its finalized one, unless that is newer than the store's.
          ∃ applied, applyLightClientUpdate store { best with
              finalizedHeader :=
                if store.finalizedHeader.beacon.slot < best.finalizedHeader.beacon.slot then
                  best.finalizedHeader
                else best.attestedHeader } = .ok applied ∧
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
    processLightClientUpdate config checks store update currentSlot genesisValidatorsRoot =
      validateLightClientUpdate config checks store update currentSlot genesisValidatorsRoot >>=
        fun _ =>
          let active := update.syncAggregate.participants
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
          -- With two thirds of the committee, the update is applied if it finalizes a newer header.
          if preset.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ active * 3 ∧
              (store.finalizedHeader.beacon.slot < update.finalizedHeader.beacon.slot ∨
                -- It is also applied if it brings the first next committee, from a finality update.
                store.isNextSyncCommitteeKnown = false ∧ update.isSyncCommitteeUpdate = true ∧
                  update.isFinalityUpdate = true ∧
                  computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot =
                    computeSyncCommitteePeriodAtSlot preset update.attestedHeader.beacon.slot) then
            applyLightClientUpdate kept update >>= fun applied =>
              pure { applied with bestValidUpdate := none }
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

/-- An update passes its checks only if the period after the store's fits in 64 bits.

This holds when the store knows the next committee. -/
private theorem validateLightClientUpdate_period_lt {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (valid : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    (known : store.isNextSyncCommitteeKnown = true) :
    (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1 <
      2 ^ 64 := by
  by_contra overflow
  unfold validateLightClientUpdate at valid
  simp [known, overflow, Base.bind_ok_iff, Base.ensure_ok_iff] at valid

/-- Processing an update succeeds exactly when it passes its checks and an applied update fits.

An applied update moves the headers, the committees and the counts as applying an update does. -/
theorem processLightClientUpdate_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root} :
    processLightClientUpdate config checks store update currentSlot genesisValidatorsRoot =
        .ok after ↔
      let period := computeSyncCommitteePeriodAtSlot preset
      let active := update.syncAggregate.participants
      let finalized := update.finalizedHeader
      -- The attested header becomes the optimistic header if it is newer.
      --
      -- That needs more signers than the threshold.
      --
      -- The threshold is half the larger of the previous count and the current count, rounded down.
      --
      -- The current count here already includes the signers of the update.
      let optimistic :=
        if max store.previousMaxActiveParticipants.toNat
              (max store.currentMaxActiveParticipants.toNat active) / 2 < active ∧
            store.optimisticHeader.beacon.slot < update.attestedHeader.beacon.slot then
          update.attestedHeader
        else store.optimisticHeader
      let newer := store.finalizedHeader.beacon.slot < finalized.beacon.slot
      -- An update with two thirds of the committee is applied if it finalizes a newer header.
      --
      -- With two thirds, it is also applied if it brings the first next committee.
      let applied := preset.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ active * 3 ∧
        (newer ∨ store.isNextSyncCommitteeKnown = false ∧ update.isSyncCommitteeUpdate = true ∧
          -- That committee must come from a finality update.
          update.isFinalityUpdate = true ∧
          -- Its finalized header must then be in the period of its attested header.
          period finalized.beacon.slot = period update.attestedHeader.beacon.slot)
      let rotated := applied ∧ store.isNextSyncCommitteeKnown = true ∧
        (period finalized.beacon.slot).toNat = (period store.finalizedHeader.beacon.slot).toNat + 1
      -- The current count of signers takes the signers of the update, if they are more.
      let current := max store.currentMaxActiveParticipants active.toUInt64
      validateLightClientUpdate config checks store update currentSlot genesisValidatorsRoot =
          .ok () ∧
        -- Without a known next committee, an applied update fails outside the period of the store.
        --
        -- That is, the finalized header of the update must then be in the period of the store.
        (applied → store.isNextSyncCommitteeKnown = false →
          period finalized.beacon.slot = period store.finalizedHeader.beacon.slot) ∧
        after = { store with
          finalizedHeader := if applied ∧ newer then finalized else store.finalizedHeader
          currentSyncCommittee :=
            if rotated then store.nextSyncCommittee else store.currentSyncCommittee
          nextSyncCommittee :=
            if applied ∧ store.isNextSyncCommitteeKnown = false ∨ rotated then
              update.nextSyncCommittee
            else store.nextSyncCommittee
          -- An applied update leaves the store with no best update.
          --
          -- Otherwise it becomes the best if it ranks above the kept one, or if none is kept.
          bestValidUpdate :=
            if applied then none
            else if store.bestValidUpdate.all (isBetterUpdate update ·) then some update
            else store.bestValidUpdate
          optimisticHeader :=
            if applied ∧ newer ∧ optimistic.beacon.slot < finalized.beacon.slot then finalized
            else optimistic
          previousMaxActiveParticipants :=
            if rotated then current else store.previousMaxActiveParticipants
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
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after)
    (kept : after.bestValidUpdate = some best) :
    isBetterUpdate update best = false ∧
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

/-- Processing an update never moves either slot back.

It keeps a finalized slot at or below the optimistic slot when it starts there. -/
private theorem processLightClientUpdate_slots {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    store.finalizedHeader.beacon.slot ≤ after.finalizedHeader.beacon.slot ∧
      store.optimisticHeader.beacon.slot ≤ after.optimisticHeader.beacon.slot ∧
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
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    let active := update.syncAggregate.participants
    -- The current count first takes the signers of the update, if they are more.
    let current := max store.currentMaxActiveParticipants.toNat active
    -- The optimistic header becomes the attested header if it is newer.
    --
    -- That also needs more signers than the threshold.
    --
    -- That threshold is half the larger of the previous count and the current count, rounded down.
    let optimistic :=
      if active > max store.previousMaxActiveParticipants.toNat current / 2 ∧
          update.attestedHeader.beacon.slot > store.optimisticHeader.beacon.slot then
        update.attestedHeader
      else store.optimisticHeader
    let finalized := update.finalizedHeader
    -- With two thirds of the committee, a newer finalized header replaces the finalized header.
    let newer := active * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2 ∧
      finalized.beacon.slot > store.finalizedHeader.beacon.slot
    -- If it opens the next period while the next committee is known, the counts move back a period.
    let rotated := newer ∧ store.isNextSyncCommitteeKnown = true ∧
      (computeSyncCommitteePeriodAtSlot preset finalized.beacon.slot).toNat =
        (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1
    after.finalizedHeader = (if newer then finalized else store.finalizedHeader) ∧
      -- A newer finalized header also replaces the optimistic header if it is newer than that one.
      after.optimisticHeader =
        (if newer ∧ finalized.beacon.slot > optimistic.beacon.slot then finalized
          else optimistic) ∧
      after.currentMaxActiveParticipants.toNat = (if rotated then 0 else current) ∧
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

/--
After an update, the optimistic header is the attested header if more than the threshold signed.
-/
theorem processLightClientUpdate_optimisticHeader {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    let active := update.syncAggregate.participants
    -- The attested header must also be newer than the optimistic header.
    --
    -- The threshold is half the larger of the previous count and the current count, rounded down.
    --
    -- The current count has first taken the signers of the update, if they are more.
    let optimistic :=
      if active > max store.previousMaxActiveParticipants.toNat
            (max store.currentMaxActiveParticipants.toNat active) / 2 ∧
          update.attestedHeader.beacon.slot > store.optimisticHeader.beacon.slot then
        update.attestedHeader
      -- Otherwise the optimistic header stays.
      else store.optimisticHeader
    -- With two thirds of the committee, a newer finalized header may replace it.
    --
    -- It does so only if that header is newer still.
    after.optimisticHeader =
      if active * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2 ∧
          update.finalizedHeader.beacon.slot > store.finalizedHeader.beacon.slot ∧
          update.finalizedHeader.beacon.slot > optimistic.beacon.slot then
        update.finalizedHeader
      else optimistic := by
  have fields := (processLightClientUpdate_fields computed).2.1
  simp only [and_assoc] at fields
  exact fields

/-- After an update, the finalized header is its finalized header if that is newer.

That needs two thirds of the committee to sign; otherwise the finalized header stays. -/
theorem processLightClientUpdate_finalizedHeader {config : Config} {checks : SignatureChecks}
    {store after : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    after.finalizedHeader =
      if update.syncAggregate.participants * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2 ∧
          update.finalizedHeader.beacon.slot > store.finalizedHeader.beacon.slot then
        update.finalizedHeader
      else store.finalizedHeader :=
  (processLightClientUpdate_fields computed).1

/-- After an update, the current count of signers first takes the signers of the update, if more.

The counts then move back a period when a newer finalized header falls in the next period.

That needs two thirds of the committee, and a store that knows the next committee.

The previous count then takes that larger count, and the current count is zero. -/
theorem processLightClientUpdate_maxActiveParticipants {config : Config}
    {checks : SignatureChecks} {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    let active := update.syncAggregate.participants
    let current := max store.currentMaxActiveParticipants.toNat active
    let rotated := active * 3 ≥ preset.SYNC_COMMITTEE_SIZE.toNat * 2 ∧
      update.finalizedHeader.beacon.slot > store.finalizedHeader.beacon.slot ∧
      store.isNextSyncCommitteeKnown = true ∧
      (computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot).toNat =
        (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat + 1
    after.currentMaxActiveParticipants.toNat = (if rotated then 0 else current) ∧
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
      --
      -- The relevance check below already implies it, as a period is at most its slot.
      (store.isNextSyncCommitteeKnown = true →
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
        -- Or the update brings a next committee.
        --
        -- It brings one when the store has none and the update carries one.
        store.isNextSyncCommitteeKnown = false ∧ update.isSyncCommitteeUpdate = true ∧
          -- Its attested slot must also be in the period of the store.
          computeSyncCommitteePeriodAtSlot preset update.attestedHeader.beacon.slot =
            computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot) ∧
      -- The finality check passes.
      validateFinality config update = .ok () ∧
      -- An update without a committee branch carries the zero committee.
      (update.isSyncCommitteeUpdate = false →
        update.nextSyncCommittee = SyncCommittee.empty preset) ∧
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
        -- The signature check takes the keys of the signing members.
        --
        -- They are members of the committee of the signature period.
        --
        -- It accepts them on that signing root.
        checks.fastAggregateVerify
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

/-- Processing a light client update succeeds exactly when validation does.

On failure, it returns the same error. -/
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
    have mono {a b : Slot} (le : a ≤ b) :
        computeSyncCommitteePeriodAtSlot preset a ≤ computeSyncCommitteePeriodAtSlot preset b := by
      rw [UInt64.le_iff_toNat_le, toNat_computeSyncCommitteePeriodAtSlot,
        toNat_computeSyncCommitteePeriodAtSlot]
      exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp le)
    -- The signature is in the store's period, so the attested header is no later.
    have same := signaturePeriod.resolve_right fun next => by simp [unknown] at next
    have upper := mono (UInt64.le_of_lt signed)
    rw [same] at upper
    apply UInt64.le_antisymm (UInt64.le_trans (mono finalized) upper)
    rcases applied.2 with newer | learning
    · exact mono (UInt64.le_of_lt newer)
    -- An update that supplies the first next committee has both headers in the same period.
    · rw [learning.2.2.2]
      rcases relevant with later | committee
      · exact mono (UInt64.le_of_lt later)
      · exact UInt64.le_of_eq committee.2.2.symm

end Checks

end EthLib.Consensus
