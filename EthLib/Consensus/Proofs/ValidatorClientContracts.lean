module

public import EthLib.Consensus.Containers.BuilderConfig
public import EthLib.Consensus.Containers.Forked
public import EthLib.Consensus.SlashingProtection
import EthLib.Consensus.Proofs.Containers.Forked

/-!
# Proofs: the contracts of the slashing limits, the builder entries and the forked state

A slashing limit raised over some records is the greatest of the limit and their values.

The slot limit takes the greatest slot of the blocks.

The epoch limits take the greatest source and the greatest target of the votes, each on its own.

A key keeps no limit until a record of its kind gives one.

A builder entry serves a slot when its URL and its authentication data are not empty.

Its authentication must also name the slot.

A forked state, as a value with its fork, keeps its fork and reads back its state there.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The maximum of 64-bit integers is associative. -/
private theorem max_assoc_uint64 (a b c : UInt64) : max (max a b) c = max a (max b c) := by
  simp only [UInt64.max_def]
  repeat' split
  all_goals first
    | rfl
    | (simp only [UInt64.le_iff_toNat_le] at *; apply UInt64.toNat_inj.mp; omega)

/-- The greatest of a value and a list, after one more value, is the greatest after that value. -/
private theorem max?_toList_append_cons (limit : Option UInt64) (value : UInt64)
    (rest : List UInt64) :
    (limit.toList ++ value :: rest).max? =
      ((some (limit.elim value fun old => max old value)).toList ++ rest).max? := by
  cases limit with
  | none => simp
  | some old =>
    simp only [Option.toList_some, List.cons_append, List.nil_append, List.max?_cons,
      Option.elim_some, Option.some.injEq]
    cases rest.max? <;> simp [Option.elim, max_assoc_uint64]

/-- A slot limit raised over some blocks is the greatest of the limit and their slots.

With no limit and no block, there is none. -/
theorem foldl_raiseSlotLimit :
    ∀ (blocks : List SignedBlockRecord) (limit : Option Slot),
      blocks.foldl raiseSlotLimit limit = (limit.toList ++ blocks.map (·.slot)).max?
  | [], none => rfl
  | [], some _ => by simp
  | block :: rest, limit => by
    rw [List.foldl_cons, foldl_raiseSlotLimit rest, List.map_cons, max?_toList_append_cons]
    rfl

/-- Epoch limits raised over some votes take the greatest source and the greatest target.

Each is the greatest of its limit and the votes, on its own.

With no limits and no vote, there are none. -/
theorem foldl_raiseEpochLimits :
    ∀ (attestations : List SignedAttestationRecord) (limits : Option (Epoch × Epoch)),
      (attestations.foldl raiseEpochLimits limits).map Prod.fst =
          ((limits.map Prod.fst).toList ++ attestations.map (·.sourceEpoch)).max? ∧
        (attestations.foldl raiseEpochLimits limits).map Prod.snd =
          ((limits.map Prod.snd).toList ++ attestations.map (·.targetEpoch)).max?
  | [], none => ⟨rfl, rfl⟩
  | [], some _ => by simp
  | attestation :: rest, limits => by
    rw [List.foldl_cons, (foldl_raiseEpochLimits rest _).1, (foldl_raiseEpochLimits rest _).2,
      List.map_cons, List.map_cons, max?_toList_append_cons, max?_toList_append_cons]
    cases limits <;> exact ⟨rfl, rfl⟩

/-- The limits of a key raised over one of its entries. -/
theorem InterchangeEntry.raiseLimits_eq
    -- An entry of the interchange file, for one key.
    (entry : InterchangeEntry)
    -- The slot limit so far, maybe absent, and the source and target limits, absent together.
    (limits : Option Slot × Option (Epoch × Epoch)) :
    -- The slot limit is the greatest of the limit and the slots of its blocks.
    (entry.raiseLimits limits).1 =
        (limits.1.toList ++ entry.signedBlocks.map (·.slot)).max? ∧
      -- The source limit is the greatest of the limit and the source epochs of its votes.
      (entry.raiseLimits limits).2.map Prod.fst =
        ((limits.2.map Prod.fst).toList ++ entry.signedAttestations.map (·.sourceEpoch)).max? ∧
      -- The target limit is the greatest of the limit and the target epochs of its votes.
      (entry.raiseLimits limits).2.map Prod.snd =
        ((limits.2.map Prod.snd).toList ++ entry.signedAttestations.map (·.targetEpoch)).max? :=
  ⟨foldl_raiseSlotLimit _ _, foldl_raiseEpochLimits _ _⟩

/-- A builder entry serves a slot exactly when its URL and its authentication data are not empty.

Its authentication must also name the slot. -/
theorem BuilderEntry.serves_eq_true_iff {entry : BuilderEntry} {slot : Slot} :
    entry.serves slot = true ↔
      entry.url.text ≠ "" ∧ entry.auth.message.data.data.size ≠ 0 ∧
        entry.auth.message.slot = slot := by
  simp [BuilderEntry.serves, and_assoc]

/-- A forked state, as a value with its fork, keeps its fork and reads back its state there. -/
theorem ForkedBeaconState.toForked_eq {preset : Preset} (forked : ForkedBeaconState preset) :
    forked.toForked.fork = forked.fork ∧
      forked.toForked.get? forked.fork = some forked.state :=
  ⟨rfl, Forked.get?_fork forked.toForked⟩

end EthLib.Consensus
