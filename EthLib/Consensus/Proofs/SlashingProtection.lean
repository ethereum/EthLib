module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.Json.Document
public import EthLib.Consensus.SlashingProtection
public import EthLib.Consensus.Proofs.SlashingProtectionLimits
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Serialization.Proofs.Ssz.Codec.JsonHex
public import EthLib.Serialization.Proofs.Ssz.Codec.JsonLaws
public import Std.Data.TreeMap.Lemmas
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.MapM

/-!
# Proofs: slashing protection

A signer checks each message against its record, and then records it.

Such a signer signs a slashable pair only when two messages share a signing root.

This holds also for a signer that imports files between its messages.

The statement holds for any function that gives the signing root of a message.

Since slashable messages are different messages, each such pair is a collision of signing roots.
-/

@[expose] public section

namespace EthLib.Consensus

open Lean Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- Two errors with one code come from one constructor. -/
theorem SlashingProtectionError.code_injective (e₁ e₂ : SlashingProtectionError)
    (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  -- Each code is one more than the index of its constructor.
  have back : ∀ e : SlashingProtectionError, e.code.toNat - 1 = e.ctorIdx := by
    intro e
    cases e <;> rfl
  rw [← back e₁, ← back e₂, h]

/-! ## The conditions -/

/-- The second condition holds exactly when the slot is after the least one, or a repeat. -/
theorem checkBlockSlot_eq_ok_iff {blocks : List SignedBlockRecord} {slot : Slot}
    {signingRoot : Root} :
    checkBlockSlot blocks slot signingRoot = .ok () ↔
      ∀ minimum, minBlockSlot blocks = some minimum →
        minimum < slot ∨ isRepeatBlock blocks slot signingRoot = true := by
  unfold checkBlockSlot
  split <;> simp_all [ensure_ok_iff]

/-- The fourth condition holds exactly when the source epoch is at least the least one. -/
theorem checkSourceEpoch_eq_ok_iff {attestations : List SignedAttestationRecord}
    {sourceEpoch : Epoch} :
    checkSourceEpoch attestations sourceEpoch = .ok () ↔
      ∀ minimum, minSourceEpoch attestations = some minimum → minimum ≤ sourceEpoch := by
  unfold checkSourceEpoch
  split <;> simp_all [ensure_ok_iff]

/-- The fifth condition holds exactly when the target epoch is after the least one, or a repeat. -/
theorem checkTargetEpoch_eq_ok_iff {attestations : List SignedAttestationRecord}
    {sourceEpoch targetEpoch : Epoch} {signingRoot : Root} :
    checkTargetEpoch attestations sourceEpoch targetEpoch signingRoot = .ok () ↔
      ∀ minimum, minTargetEpoch attestations = some minimum →
        minimum < targetEpoch ∨
          isRepeatAttestation attestations sourceEpoch targetEpoch signingRoot = true := by
  unfold checkTargetEpoch
  split <;> simp_all [ensure_ok_iff]

/-- A block may be signed exactly when it meets the first two conditions.

No recorded block of its slot has another signing root, or none.

Its slot is after the least recorded slot, or some record has its slot and signing root. -/
theorem checkBlockSigning_eq_ok_iff {blocks : List SignedBlockRecord} {slot : Slot}
    {signingRoot : Root} :
    checkBlockSigning blocks slot signingRoot = .ok () ↔
      (∀ block ∈ blocks, block.conflictsWith slot signingRoot = false) ∧
      ∀ minimum, minBlockSlot blocks = some minimum →
        minimum < slot ∨ isRepeatBlock blocks slot signingRoot = true := by
  rw [checkBlockSigning, bind_unit_ok_iff, ensure_ok_iff, checkBlockSlot_eq_ok_iff]

/-- A vote may be signed exactly when it meets the last three conditions. -/
theorem checkAttestationSigning_eq_ok_iff {attestations : List SignedAttestationRecord}
    {sourceEpoch targetEpoch : Epoch} {signingRoot : Root} :
    -- The signing check of the vote against the records passes.
    checkAttestationSigning attestations sourceEpoch targetEpoch signingRoot = .ok () ↔
      -- No recorded vote is slashable with it, as a record sees it.
      (∀ attestation ∈ attestations,
        attestation.isSlashableWith sourceEpoch targetEpoch signingRoot = false) ∧
      -- Its source epoch is at least the least recorded one.
      (∀ minimum, minSourceEpoch attestations = some minimum → minimum ≤ sourceEpoch) ∧
      -- Its target epoch is after the least recorded one.
      ∀ minimum, minTargetEpoch attestations = some minimum →
        minimum < targetEpoch ∨
          -- Or some record has its epochs and signing root.
          isRepeatAttestation attestations sourceEpoch targetEpoch signingRoot = true := by
  rw [checkAttestationSigning, bind_unit_ok_iff, ensure_ok_iff, bind_unit_ok_iff,
    checkSourceEpoch_eq_ok_iff, checkTargetEpoch_eq_ok_iff]

/-! ## The conditions in plain terms -/

/-- A recorded block conflicts with a new block exactly when it has its slot and not its root.

A record without a root conflicts with every block of its slot. -/
theorem SignedBlockRecord.conflictsWith_eq_true_iff {block : SignedBlockRecord} {slot : Slot}
    {signingRoot : Root} :
    block.conflictsWith slot signingRoot = true ↔
      block.slot = slot ∧ block.signingRoot ≠ some signingRoot := by
  simp [SignedBlockRecord.conflictsWith]

/-- A recorded vote is slashable with a new vote exactly when one of three cases holds.

The two have one target epoch and the record has another signing root, or none.

The new vote surrounds the recorded one, or the recorded one surrounds the new one. -/
theorem SignedAttestationRecord.isSlashableWith_eq_true_iff
    {attestation : SignedAttestationRecord} {sourceEpoch targetEpoch : Epoch}
    {signingRoot : Root} :
    attestation.isSlashableWith sourceEpoch targetEpoch signingRoot = true ↔
      (attestation.targetEpoch = targetEpoch ∧ attestation.signingRoot ≠ some signingRoot) ∨
        (sourceEpoch < attestation.sourceEpoch ∧ attestation.targetEpoch < targetEpoch) ∨
        (attestation.sourceEpoch < sourceEpoch ∧ targetEpoch < attestation.targetEpoch) := by
  simp [SignedAttestationRecord.isSlashableWith, or_assoc]

/-- The least value of a field over a list: some member attains it, and none is below it. -/
private theorem min?_map_eq_some_iff {α : Type} (field : α → UInt64) {records : List α}
    {minimum : UInt64} :
    (records.map field).min? = some minimum ↔
      (∃ record ∈ records, field record = minimum) ∧
      ∀ record ∈ records, minimum ≤ field record := by
  rw [List.min?_eq_some_iff]
  refine ⟨fun ⟨member, least⟩ => ⟨List.mem_map.mp member, fun record kept => ?_⟩,
    fun ⟨member, least⟩ => ⟨List.mem_map.mpr member, ?_⟩⟩
  · exact least _ (List.mem_map.mpr ⟨record, kept, rfl⟩)
  · intro value mapped
    obtain ⟨record, kept, rfl⟩ := List.mem_map.mp mapped
    exact least record kept

/-- A bound that closes downwards holds at the least value exactly when some member meets it.

An empty list and the exception count as passing. -/
private theorem forall_min?_map_iff {α : Type} (field : α → UInt64) {records : List α}
    {passes : UInt64 → Prop} {exception : Prop}
    (lower : ∀ {a b}, a ≤ b → passes b → passes a) :
    (∀ minimum, (records.map field).min? = some minimum → passes minimum ∨ exception) ↔
      records = [] ∨ (∃ record ∈ records, passes (field record)) ∨ exception := by
  cases computed : (records.map field).min? with
  | none =>
    have empty : records = [] := by
      simpa only [List.min?_eq_none_iff, List.map_eq_nil_iff] using computed
    simp [empty]
  | some minimum =>
    obtain ⟨⟨first, member, same⟩, least⟩ := (min?_map_eq_some_iff field).mp computed
    constructor
    · intro checked
      rcases checked minimum rfl with passed | excepted
      · exact .inr (.inl ⟨first, member, same.symm ▸ passed⟩)
      · exact .inr (.inr excepted)
    · rintro (empty | ⟨record, kept, passed⟩ | excepted) value selected
      · exact (List.ne_nil_of_mem member empty).elim
      · cases Option.some.inj selected
        exact .inl (lower (least record kept) passed)
      · exact .inr excepted

/-- The second condition fails exactly at a least slot at least the slot.

The block is then no repeat either. -/
theorem checkBlockSlot_eq_error_iff {blocks : List SignedBlockRecord} {slot : Slot}
    {signingRoot : Root} {e : SlashingProtectionError} :
    checkBlockSlot blocks slot signingRoot = .error e ↔
      ∃ minimum, minBlockSlot blocks = some minimum ∧ e = .blockSlotTooLow slot minimum ∧
        slot ≤ minimum ∧ isRepeatBlock blocks slot signingRoot = false := by
  unfold checkBlockSlot
  cases minBlockSlot blocks <;> simp [ensure_eq_error_iff, and_comm]

/-- The fourth condition fails exactly at a least source epoch above the source epoch. -/
theorem checkSourceEpoch_eq_error_iff {attestations : List SignedAttestationRecord}
    {sourceEpoch : Epoch} {e : SlashingProtectionError} :
    checkSourceEpoch attestations sourceEpoch = .error e ↔
      ∃ minimum, minSourceEpoch attestations = some minimum ∧
        e = .sourceEpochTooLow sourceEpoch minimum ∧ sourceEpoch < minimum := by
  unfold checkSourceEpoch
  cases minSourceEpoch attestations <;> simp [ensure_eq_error_iff, and_comm]

/-- The fifth condition fails exactly at a least target epoch at least the target.

The vote is then no repeat either. -/
theorem checkTargetEpoch_eq_error_iff {attestations : List SignedAttestationRecord}
    {sourceEpoch targetEpoch : Epoch} {signingRoot : Root} {e : SlashingProtectionError} :
    checkTargetEpoch attestations sourceEpoch targetEpoch signingRoot = .error e ↔
      ∃ minimum, minTargetEpoch attestations = some minimum ∧
        e = .targetEpochTooLow targetEpoch minimum ∧
        targetEpoch ≤ minimum ∧
        isRepeatAttestation attestations sourceEpoch targetEpoch signingRoot = false := by
  unfold checkTargetEpoch
  cases minTargetEpoch attestations <;> simp [ensure_eq_error_iff, and_comm]

/-- A block passes exactly when no record conflicts with it and a record is at a slot up to its own.

A record at its slot is then a repeat, since it does not conflict.

A key without a recorded block meets the slot bound too. -/
theorem checkBlock_eq_ok_iff {interchange : Interchange} {pubkey : BLSPubkey}
    {slot : Slot} {root : Root} :
    interchange.checkBlock pubkey slot root = .ok () ↔
      (∀ block ∈ interchange.blocksOf pubkey, block.conflictsWith slot root = false) ∧
      (interchange.blocksOf pubkey = [] ∨
        ∃ block ∈ interchange.blocksOf pubkey, block.slot ≤ slot) := by
  rw [Interchange.checkBlock, checkBlockSigning_eq_ok_iff]
  refine and_congr_right fun clear => ?_
  have bound := forall_min?_map_iff SignedBlockRecord.slot (records := interchange.blocksOf pubkey)
    (passes := (· ≤ slot)) (exception := False) fun below above => UInt64.le_trans below above
  simp only [or_false] at bound
  rw [← bound, minBlockSlot]
  refine forall_congr' fun minimum => imp_congr_right fun computed => ?_
  obtain ⟨⟨first, member, rfl⟩, least⟩ := (min?_map_eq_some_iff _).mp computed
  constructor
  · rintro (after | repeated)
    · exact UInt64.le_of_lt after
    · obtain ⟨block, kept, same⟩ := List.any_eq_true.mp repeated
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      exact same.1 ▸ least block kept
  · intro below
    rcases UInt64.lt_or_eq_of_le below with after | equal
    · exact .inl after
    · -- The least record has the slot, and it does not conflict, so it has the root.
      refine .inr (List.any_eq_true.mpr ⟨first, member, ?_⟩)
      have kept := clear first member
      simp only [SignedBlockRecord.conflictsWith, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        bne_eq_false_iff_eq] at kept
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨equal, kept.resolve_left fun h => h equal⟩

/-- A vote passes exactly when no record is slashable with it and it meets both epoch bounds. -/
theorem checkAttestation_eq_ok_iff {interchange : Interchange} {pubkey : BLSPubkey}
    {source target : Epoch} {root : Root} :
    -- The check of the vote for the key passes.
    interchange.checkAttestation pubkey source target root = .ok () ↔
      -- No record of the key is slashable with the vote.
      (∀ att ∈ interchange.attestationsOf pubkey,
        att.isSlashableWith source target root = false) ∧
      -- The key has no recorded vote, or the source epoch is at least some recorded source epoch.
      (interchange.attestationsOf pubkey = [] ∨
        ∃ att ∈ interchange.attestationsOf pubkey, att.sourceEpoch ≤ source) ∧
      -- The key has no recorded vote, or the target epoch is after some recorded target epoch.
      (interchange.attestationsOf pubkey = [] ∨
        (∃ att ∈ interchange.attestationsOf pubkey, att.targetEpoch < target) ∨
        -- Or the vote is a repeat of a recorded vote.
        isRepeatAttestation (interchange.attestationsOf pubkey) source target root = true) := by
  rw [Interchange.checkAttestation, checkAttestationSigning_eq_ok_iff]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · simpa only [or_false, minSourceEpoch] using
      forall_min?_map_iff SignedAttestationRecord.sourceEpoch (passes := (· ≤ source))
        (exception := False) fun below above => UInt64.le_trans below above
  · exact forall_min?_map_iff SignedAttestationRecord.targetEpoch
      fun below above => UInt64.lt_of_le_of_lt below above

/-- The block check fails with the error of the first condition the block fails. -/
theorem checkBlock_eq_error_iff {interchange : Interchange} {pubkey : BLSPubkey}
    {slot : Slot} {root : Root} {e : SlashingProtectionError} :
    -- The check of the block for the key fails with `e`.
    interchange.checkBlock pubkey slot root = .error e ↔
      -- Either `e` reports a slashable block, and a record of the key conflicts with it.
      (e = .slashableBlock slot ∧
        ∃ block ∈ interchange.blocksOf pubkey, block.conflictsWith slot root = true) ∨
      -- Or `e` reports a low slot against a least recorded slot `minimum`.
      (∃ minimum, e = .blockSlotTooLow slot minimum ∧
        -- Some record of the key has the slot `minimum`.
        (∃ block ∈ interchange.blocksOf pubkey, block.slot = minimum) ∧
        -- Every record of the key has its slot at least `minimum`.
        (∀ block ∈ interchange.blocksOf pubkey, minimum ≤ block.slot) ∧
        -- The slot of the block is below `minimum`.
        slot < minimum) := by
  rw [Interchange.checkBlock, checkBlockSigning, bind_eq_error_iff, ensure_eq_error_iff]
  simp only [ensure_ok_iff, checkBlockSlot_eq_error_iff, minBlockSlot, min?_map_eq_some_iff,
    Classical.not_forall, Bool.not_eq_false, exists_prop]
  refine or_congr and_comm ⟨?_, ?_⟩
  · rintro ⟨_, clear, minimum, ⟨attained, least⟩, error, atMost, fresh⟩
    refine ⟨minimum, error, attained, least, ?_⟩
    obtain ⟨first, member, rfl⟩ := attained
    rcases UInt64.lt_or_eq_of_le atMost with below | equal
    · exact below
    · -- A record at the slot has the root, since it does not conflict, so the block is a repeat.
      refine absurd (List.any_eq_true.mpr ⟨first, member, ?_⟩) (Bool.not_eq_true _ ▸ fresh)
      have kept := clear first member
      simp only [SignedBlockRecord.conflictsWith, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        bne_eq_false_iff_eq] at kept
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨equal.symm, kept.resolve_left fun h => h equal.symm⟩
  · rintro ⟨minimum, error, attained, least, below⟩
    -- No record has the slot, so none conflicts with the block and none is a repeat.
    have absent : ∀ block ∈ interchange.blocksOf pubkey, block.slot ≠ slot :=
      fun block member same => UInt64.not_le.mpr (same ▸ below) (least block member)
    refine ⟨(), fun block member => ?_, minimum, ⟨attained, least⟩, error,
      UInt64.le_of_lt below, ?_⟩
    · simp [SignedBlockRecord.conflictsWith, absent block member]
    · simpa [isRepeatBlock] using fun block member same _ => absent block member same

/-- The vote check fails with the error of the first condition the vote fails. -/
theorem checkAttestation_eq_error_iff {interchange : Interchange} {pubkey : BLSPubkey}
    {source target : Epoch} {root : Root} {e : SlashingProtectionError} :
    -- The check of the vote for the key fails with `e`.
    interchange.checkAttestation pubkey source target root = .error e ↔
      -- Either `e` reports a slashable vote, and a record of the key is slashable with it.
      (e = .slashableAttestation source target ∧
        ∃ att ∈ interchange.attestationsOf pubkey,
          att.isSlashableWith source target root = true) ∨
      -- Or `e` reports a low source epoch against a least recorded source epoch `minimum`.
      (∃ minimum, e = .sourceEpochTooLow source minimum ∧
        -- No record of the key is slashable with the vote.
        (∀ att ∈ interchange.attestationsOf pubkey,
          att.isSlashableWith source target root = false) ∧
        -- Some record of the key has the source epoch `minimum`.
        (∃ att ∈ interchange.attestationsOf pubkey, att.sourceEpoch = minimum) ∧
        -- Every record of the key has its source epoch at least `minimum`.
        (∀ att ∈ interchange.attestationsOf pubkey, minimum ≤ att.sourceEpoch) ∧
        -- The source epoch of the vote is below `minimum`.
        source < minimum) ∨
      -- Or `e` reports a low target epoch against a least recorded target epoch `minimum`.
      (∃ minimum, e = .targetEpochTooLow target minimum ∧
        -- No record of the key is slashable with the vote.
        (∀ att ∈ interchange.attestationsOf pubkey,
          att.isSlashableWith source target root = false) ∧
        -- Some record of the key has its source epoch at most that of the vote.
        (∃ att ∈ interchange.attestationsOf pubkey, att.sourceEpoch ≤ source) ∧
        -- Some record of the key has the target epoch `minimum`.
        (∃ att ∈ interchange.attestationsOf pubkey, att.targetEpoch = minimum) ∧
        -- Every record of the key has its target epoch at least `minimum`.
        (∀ att ∈ interchange.attestationsOf pubkey, minimum ≤ att.targetEpoch) ∧
        -- The target epoch of the vote is at most `minimum`.
        target ≤ minimum ∧
        -- The vote is not a repeat of a recorded vote.
        isRepeatAttestation (interchange.attestationsOf pubkey) source target root = false) := by
  rw [Interchange.checkAttestation, checkAttestationSigning, bind_eq_error_iff,
    ensure_eq_error_iff]
  simp only [ensure_ok_iff, bind_eq_error_iff, checkSourceEpoch_eq_error_iff,
    checkTargetEpoch_eq_error_iff, minSourceEpoch, minTargetEpoch, min?_map_eq_some_iff,
    Classical.not_forall, Bool.not_eq_false, exists_prop]
  have sourceOk : ∀ u : Unit,
      checkSourceEpoch (interchange.attestationsOf pubkey) source = .ok u ↔
      interchange.attestationsOf pubkey = [] ∨
        ∃ att ∈ interchange.attestationsOf pubkey, att.sourceEpoch ≤ source := fun () => by
    rw [checkSourceEpoch_eq_ok_iff]
    simpa only [or_false, minSourceEpoch] using
      forall_min?_map_iff SignedAttestationRecord.sourceEpoch (passes := (· ≤ source))
        (exception := False) fun below above => UInt64.le_trans below above
  simp only [sourceOk]
  refine or_congr and_comm ⟨?_, ?_⟩
  · rintro ⟨_, clear, ⟨minimum, ⟨attained, least⟩, error, above⟩ |
      ⟨_, sourced, minimum, ⟨⟨first, member, same⟩, least⟩, error, bound⟩⟩
    · exact .inl ⟨minimum, error, clear, attained, least, above⟩
    · exact .inr ⟨minimum, error, clear, sourced.resolve_left (List.ne_nil_of_mem member),
        ⟨first, member, same⟩, least, bound⟩
  · rintro (⟨minimum, error, clear, attained, least, above⟩ |
      ⟨minimum, error, clear, sourced, attained, least, bound⟩)
    · exact ⟨(), clear, .inl ⟨minimum, ⟨attained, least⟩, error, above⟩⟩
    · exact ⟨(), clear,
        .inr ⟨(), .inr sourced, minimum, ⟨attained, least⟩, error, bound⟩⟩

/-- A recorded block that conflicts with a new block makes the block check fail. -/
theorem checkBlock_eq_error_of_conflictsWith {interchange : Interchange} {pubkey : BLSPubkey}
    {slot : Slot} {root : Root} {block : SignedBlockRecord}
    (member : block ∈ interchange.blocksOf pubkey)
    (conflict : block.conflictsWith slot root = true) :
    interchange.checkBlock pubkey slot root = .error (.slashableBlock slot) :=
  checkBlock_eq_error_iff.mpr (.inl ⟨rfl, block, member, conflict⟩)

/-- A recorded vote that is slashable with a new vote makes the vote check fail. -/
theorem checkAttestation_eq_error_of_isSlashableWith {interchange : Interchange}
    {pubkey : BLSPubkey} {source target : Epoch} {root : Root} {att : SignedAttestationRecord}
    (member : att ∈ interchange.attestationsOf pubkey)
    (slashable : att.isSlashableWith source target root = true) :
    interchange.checkAttestation pubkey source target root =
      .error (.slashableAttestation source target) :=
  checkAttestation_eq_error_iff.mpr (.inl ⟨rfl, att, member, slashable⟩)

/-! ## Reading back the file -/

namespace Interchange

/-- A 64-bit integer that the file writes reads back as itself. -/
theorem readUInt64_uint64Json (path : String) (value : UInt64) :
    readUInt64 path (uint64Json value) = .ok value := by
  simp only [readUInt64, uint64Json, Serialization.Ssz.decimalJson, readString, bind, Except.bind]
  rw [Serialization.Ssz.readNat_str]
  simp [Base.Uint64.ofNat?_toNat]

/-- Bytes that the file writes read back as themselves. -/
theorem readBytes_bytesJson (path : String) {size : Nat} (bytes : Vector UInt8 size) :
    readBytes path size (bytesJson bytes) = .ok bytes := by
  simp [readBytes, bytesJson, readString, bind, Except.bind, Serialization.Ssz.ofHex_toHex]

/-- The signing root of a record that the file writes reads back as itself.

A record without a root is written without the name, and reads back as having none. -/
theorem readSigningRoot_signingRootFields (path : String) (base : List (String × Json))
    (root : Option Root) (named : ∀ pair ∈ base, pair.1 ≠ "signing_root")
    (distinct : base.Pairwise fun a b => a.1 ≠ b.1) :
    readSigningRoot path (Json.mkObj (base ++ signingRootFields root)) = .ok root := by
  cases root with
  | none =>
    have absent := Base.Json.getObjVal?_mkObj_of_not_mem
      (pairs := base ++ signingRootFields none) (name := "signing_root") (by
        simp only [signingRootFields, List.append_nil, List.mem_map, not_exists, not_and]
        exact fun pair mem eq => named pair mem eq)
    simp [readSigningRoot, absent]
  | some root =>
    have found := Base.Json.getObjVal?_mkObj
      (pairs := base ++ signingRootFields (some root)) (name := "signing_root")
      (value := bytesJson root) (by
        simp only [signingRootFields, List.pairwise_append, distinct, List.mem_singleton,
          forall_eq, ne_eq, List.pairwise_singleton, true_and]
        exact fun a mem => named a mem) (by simp [signingRootFields])
    simp [readSigningRoot, found, readBytes_bytesJson, bind, Except.bind, pure, Except.pure]

/-- A block that the file writes reads back as itself. -/
theorem readBlock_blockJson (path : String) (block : SignedBlockRecord) :
    readBlock path (blockJson block) = .ok block := by
  have slot := Base.Json.getObjVal?_mkObj
    (pairs := [("slot", uint64Json block.slot)] ++ signingRootFields block.signingRoot)
    (name := "slot") (value := uint64Json block.slot)
    (by cases block.signingRoot <;> simp [signingRootFields]) (by simp)
  have root := readSigningRoot_signingRootFields path [("slot", uint64Json block.slot)]
    block.signingRoot (by simp) (by simp)
  simp only [readBlock, blockJson, field, slot, readUInt64_uint64Json, root, bind, Except.bind,
    pure, Except.pure]

/-- A vote that the file writes reads back as itself. -/
theorem readAttestation_attestationJson (path : String) (attestation : SignedAttestationRecord) :
    readAttestation path (attestationJson attestation) = .ok attestation := by
  have distinct : ∀ root : Option Root, ([("source_epoch", uint64Json attestation.sourceEpoch),
      ("target_epoch", uint64Json attestation.targetEpoch)] ++ signingRootFields root).Pairwise
        fun a b => a.1 ≠ b.1 := by
    intro root
    cases root <;> simp [signingRootFields]
  have source := Base.Json.getObjVal?_mkObj
    (pairs := [("source_epoch", uint64Json attestation.sourceEpoch),
      ("target_epoch", uint64Json attestation.targetEpoch)] ++
        signingRootFields attestation.signingRoot)
    (name := "source_epoch") (value := uint64Json attestation.sourceEpoch)
    (distinct _) (by simp)
  have target := Base.Json.getObjVal?_mkObj
    (pairs := [("source_epoch", uint64Json attestation.sourceEpoch),
      ("target_epoch", uint64Json attestation.targetEpoch)] ++
        signingRootFields attestation.signingRoot)
    (name := "target_epoch") (value := uint64Json attestation.targetEpoch)
    (distinct _) (by simp)
  have root := readSigningRoot_signingRootFields path
    [("source_epoch", uint64Json attestation.sourceEpoch),
      ("target_epoch", uint64Json attestation.targetEpoch)]
    attestation.signingRoot (by simp) (by simp)
  simp only [readAttestation, attestationJson, field, source, target, readUInt64_uint64Json, root,
    bind, Except.bind, pure, Except.pure]

/-- An array that the file writes, from elements that each read back, reads back as the list. -/
theorem readArray_arr {α : Type} (path : String)
    (read : String → Json → Except SlashingProtectionError α) (write : α → Json)
    (back : ∀ path x, read path (write x) = .ok x) (xs : List α) :
    readArray path read (.arr (xs.map write).toArray) = .ok xs := by
  unfold readArray
  -- Count the positions from any start, as the recursion on the list does.
  suffices ∀ n, (((xs.map write).zipIdx n).mapM fun (element, index) =>
      read s!"{path}[{index}]" element) = .ok xs from this 0
  intro n
  induction xs generalizing n with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons, back, ih, bind, Except.bind, pure,
      Except.pure]

/-- What one key signed, as the file writes it, reads back as itself. -/
theorem readEntry_entryJson (path : String) (entry : InterchangeEntry) :
    readEntry path (entryJson entry) = .ok entry := by
  have distinct : ([("pubkey", bytesJson entry.pubkey.bytes),
      ("signed_blocks", Json.arr (entry.signedBlocks.map blockJson).toArray),
      ("signed_attestations", Json.arr (entry.signedAttestations.map attestationJson).toArray)] :
        List (String × Json)).Pairwise fun a b => a.1 ≠ b.1 := by simp
  have pubkey := Base.Json.getObjVal?_mkObj distinct
    (name := "pubkey") (value := bytesJson entry.pubkey.bytes) (by simp)
  have blocks := Base.Json.getObjVal?_mkObj distinct (name := "signed_blocks")
    (value := Json.arr (entry.signedBlocks.map blockJson).toArray) (by simp)
  have attestations := Base.Json.getObjVal?_mkObj distinct (name := "signed_attestations")
    (value := Json.arr (entry.signedAttestations.map attestationJson).toArray) (by simp)
  simp only [readEntry, entryJson, field, pubkey, blocks, attestations, readBytes_bytesJson,
    readArray_arr _ readBlock blockJson readBlock_blockJson,
    readArray_arr _ readAttestation attestationJson readAttestation_attestationJson, bind,
    Except.bind, pure, Except.pure]

/-- An interchange file reads back as itself from the document that writes it. -/
theorem ofJson_toJson (interchange : Interchange) :
    ofJson interchange.toJson = .ok interchange := by
  have metadataDistinct : ([("interchange_format_version", Json.str INTERCHANGE_FORMAT_VERSION),
      ("genesis_validators_root", bytesJson interchange.genesisValidatorsRoot)] :
        List (String × Json)).Pairwise fun a b => a.1 ≠ b.1 := by simp
  have version := Base.Json.getObjVal?_mkObj metadataDistinct
    (name := "interchange_format_version") (value := Json.str INTERCHANGE_FORMAT_VERSION)
    (by simp)
  have root := Base.Json.getObjVal?_mkObj metadataDistinct
    (name := "genesis_validators_root") (value := bytesJson interchange.genesisValidatorsRoot)
    (by simp)
  have distinct : ([("metadata", Json.mkObj [
      ("interchange_format_version", Json.str INTERCHANGE_FORMAT_VERSION),
      ("genesis_validators_root", bytesJson interchange.genesisValidatorsRoot)]),
      ("data", Json.arr (interchange.data.map entryJson).toArray)] :
        List (String × Json)).Pairwise fun a b => a.1 ≠ b.1 := by simp
  have metadata := Base.Json.getObjVal?_mkObj distinct (name := "metadata")
    (value := Json.mkObj [
      ("interchange_format_version", Json.str INTERCHANGE_FORMAT_VERSION),
      ("genesis_validators_root", bytesJson interchange.genesisValidatorsRoot)]) (by simp)
  have data := Base.Json.getObjVal?_mkObj distinct (name := "data")
    (value := Json.arr (interchange.data.map entryJson).toArray) (by simp)
  simp only [ofJson, toJson, field, metadata, data, version, root, readString,
    readBytes_bytesJson, readArray_arr _ readEntry entryJson readEntry_entryJson,
    bind, Except.bind, pure, Except.pure]
  -- The version is the one of the format, and the rebuilt file is the file.
  simp

/-! ## Reading a file that another client wrote -/

-- A path only names the place of an error, so a successful read does not depend on it.

/-- A field that is present reads the same at any error path. -/
theorem field_eq_ok_of_eq_ok {p q name : String} {document value : Json}
    (read : field p name document = .ok value) : field q name document = .ok value := by
  unfold field at *
  split at read <;> simp_all

/-- Bytes that read successfully read the same at any error path. -/
theorem readBytes_eq_ok_of_eq_ok {p q : String} {size : Nat} {document : Json}
    {bytes : Vector UInt8 size} (read : readBytes p size document = .ok bytes) :
    readBytes q size document = .ok bytes := by
  cases document <;> simp [readBytes, readString, bind, Except.bind] at *
  split at read <;> simp_all [exactBytes_eq_ok_iff]

/-- A slot or an epoch that reads successfully reads the same at any error path. -/
theorem readUInt64_eq_ok_of_eq_ok {p q : String} {document : Json} {n : UInt64}
    (read : readUInt64 p document = .ok n) : readUInt64 q document = .ok n := by
  cases document <;> simp [readUInt64, readString, bind, Except.bind] at *
  split at read
  · split at read <;> simp_all
  · cases read

/-- Item `i` of an array that reads successfully gives output `i`. -/
theorem readArray_getElem? {α : Type} {path : String}
    {read : String → Json → Except SlashingProtectionError α} {elements : Array Json}
    {xs : List α} (readAll : readArray path read (.arr elements) = .ok xs) {i : Nat}
    {element : Json} (atIndex : elements[i]? = some element) :
    -- Output `i` exists, and item `i` reads as it.
    ∃ x, xs[i]? = some x ∧ read s!"{path}[{i}]" element = .ok x := by
  unfold readArray at readAll
  obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp atIndex
  have inZip : i < (elements.toList.zipIdx).length := by simpa using bound
  refine ⟨_, List.getElem?_eq_getElem (by rw [mapM_ok_length readAll]; exact inZip), ?_⟩
  simpa using mapM_ok_getElem readAll i inZip

/-- An array that reads successfully gives one output per item. -/
theorem readArray_length {α : Type} {path : String}
    {read : String → Json → Except SlashingProtectionError α} {elements : Array Json}
    {xs : List α} (readAll : readArray path read (.arr elements) = .ok xs) :
    xs.length = elements.size := by
  unfold readArray at readAll
  simpa using mapM_ok_length readAll

/-- A document that reads successfully gives one entry per row of its data. -/
theorem ofJson_data_length {document : Json} {record : Interchange}
    (read : ofJson document = .ok record) {rows : Array Json}
    (data : field "" "data" document = .ok (.arr rows)) : record.data.length = rows.size := by
  -- A successful read has passed the version check and read the entire data array.
  simp only [ofJson, bind_ok_iff] at read
  obtain ⟨_, _, _, _, _, _, read⟩ := read
  split at read
  · simp only [bind_ok_iff, data] at read
    obtain ⟨_, _, _, _, _, found, _, all, result⟩ := read
    cases result
    cases found
    exact readArray_length all
  · cases read

/-- Row `i` of the data of a document that reads successfully gives entry `i` of its record. -/
theorem ofJson_data_getElem? {document : Json} {record : Interchange}
    (read : ofJson document = .ok record) {rows : Array Json}
    (data : field "" "data" document = .ok (.arr rows)) {i : Nat} {row : Json}
    (atRow : rows[i]? = some row) :
    -- Entry `i` exists, and row `i` reads as it.
    ∃ entry, record.data[i]? = some entry ∧ readEntry s!".data[{i}]" row = .ok entry := by
  -- A successful read has passed the version check and read the entire data array.
  simp only [ofJson, bind_ok_iff] at read
  obtain ⟨_, _, _, _, _, _, read⟩ := read
  split at read
  · simp only [bind_ok_iff, data] at read
    obtain ⟨_, _, _, _, _, found, _, all, result⟩ := read
    cases result
    cases found
    exact readArray_getElem? all atRow
  · cases read

end Interchange

/-! ## Reading back the text of the file

The text of a file reads back as a rebuilt document, whose objects can differ in shape.

A name looked up in it gives the rebuilt value, so each reader gives what it gave before.
-/

namespace Interchange

open Base.Json (canonical Distinct)

/-- No object of the file as written repeats a name. -/
theorem distinct_toJson (interchange : Interchange) : Distinct interchange.toJson := by
  have root : ∀ root : Option Root, ∀ pair ∈ signingRootFields root, Distinct pair.2 := by
    intro root
    cases root <;> simp [signingRootFields, bytesJson, Distinct.str]
  have block (block : SignedBlockRecord) : Distinct (blockJson block) := by
    refine Base.Json.distinct_mkObj
      (by cases block.signingRoot <;> simp [signingRootFields]) fun pair mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · simp only [List.mem_singleton] at mem
      subst mem
      exact .str _
    · exact root _ pair mem
  have vote (attestation : SignedAttestationRecord) : Distinct (attestationJson attestation) := by
    refine Base.Json.distinct_mkObj
      (by cases attestation.signingRoot <;> simp [signingRootFields]) fun pair mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact .str _
    · exact root _ pair mem
  have entry (entry : InterchangeEntry) : Distinct (entryJson entry) := by
    refine Base.Json.distinct_mkObj (by simp) fun pair mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .str _
    · exact .arr fun item mem => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp (by simpa using mem)
        exact block b
    · exact .arr fun item mem => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp (by simpa using mem)
        exact vote a
  refine Base.Json.distinct_mkObj (by simp) fun pair mem => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · refine Base.Json.distinct_mkObj (by simp) fun pair mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact .str _
  · exact .arr fun item mem => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp (by simpa using mem)
      exact entry e

/-- An integer as the file writes it is its own rebuilt document. -/
@[simp] theorem canonical_uint64Json (value : UInt64) :
    canonical (uint64Json value) = uint64Json value := by
  simp [uint64Json, Serialization.Ssz.decimalJson]

/-- Bytes as the file writes them are their own rebuilt document. -/
@[simp] theorem canonical_bytesJson {size : Nat} (bytes : Vector UInt8 size) :
    canonical (bytesJson bytes) = bytesJson bytes := by
  simp [bytesJson]

/-- The signing root of a record reads back from the rebuilt document of the record. -/
theorem readSigningRoot_canonical (path : String) (base : List (String × Json))
    (root : Option Root) (named : ∀ pair ∈ base, pair.1 ≠ "signing_root")
    (distinct : base.Pairwise fun a b => a.1 ≠ b.1) :
    readSigningRoot path (canonical (Json.mkObj (base ++ signingRootFields root))) =
      .ok root := by
  cases root with
  | none =>
    have absent := Base.Json.getObjVal?_canonical_mkObj_of_not_mem
      (pairs := base ++ signingRootFields none) (name := "signing_root") (by
        simp only [signingRootFields, List.append_nil, List.mem_map, not_exists, not_and]
        exact fun pair mem eq => named pair mem eq)
    simp [readSigningRoot, absent]
  | some root =>
    have found := Base.Json.getObjVal?_canonical_mkObj
      (pairs := base ++ signingRootFields (some root)) (name := "signing_root")
      (value := bytesJson root) (by
        simp only [signingRootFields, List.pairwise_append, distinct, List.mem_singleton,
          forall_eq, ne_eq, List.pairwise_singleton, true_and]
        exact fun a mem => named a mem) (by simp [signingRootFields])
    simp [readSigningRoot, found, readBytes_bytesJson, bind, Except.bind, pure, Except.pure]

/-- A block reads back from its rebuilt document. -/
theorem readBlock_canonical (path : String) (block : SignedBlockRecord) :
    readBlock path (canonical (blockJson block)) = .ok block := by
  have slot := Base.Json.getObjVal?_canonical_mkObj
    (pairs := [("slot", uint64Json block.slot)] ++ signingRootFields block.signingRoot)
    (name := "slot") (value := uint64Json block.slot)
    (by cases block.signingRoot <;> simp [signingRootFields]) (by simp)
  have root := readSigningRoot_canonical path [("slot", uint64Json block.slot)]
    block.signingRoot (by simp) (by simp)
  simp only [readBlock, blockJson, field, slot, canonical_uint64Json, readUInt64_uint64Json,
    root, bind, Except.bind, pure, Except.pure]

/-- A vote reads back from its rebuilt document. -/
theorem readAttestation_canonical (path : String) (attestation : SignedAttestationRecord) :
    readAttestation path (canonical (attestationJson attestation)) = .ok attestation := by
  have distinct : ∀ root : Option Root, ([("source_epoch", uint64Json attestation.sourceEpoch),
      ("target_epoch", uint64Json attestation.targetEpoch)] ++ signingRootFields root).Pairwise
        fun a b => a.1 ≠ b.1 := by
    intro root
    cases root <;> simp [signingRootFields]
  have source := Base.Json.getObjVal?_canonical_mkObj (distinct attestation.signingRoot)
    (name := "source_epoch") (value := uint64Json attestation.sourceEpoch) (by simp)
  have target := Base.Json.getObjVal?_canonical_mkObj (distinct attestation.signingRoot)
    (name := "target_epoch") (value := uint64Json attestation.targetEpoch) (by simp)
  have root := readSigningRoot_canonical path
    [("source_epoch", uint64Json attestation.sourceEpoch),
      ("target_epoch", uint64Json attestation.targetEpoch)]
    attestation.signingRoot (by simp) (by simp)
  simp only [readAttestation, attestationJson, field, source, target, canonical_uint64Json,
    readUInt64_uint64Json, root, bind, Except.bind, pure, Except.pure]

/-- The rebuilt document of an array that the file writes holds the rebuilt elements. -/
private theorem canonical_arr_map {α : Type} (write : α → Json) (xs : List α) :
    canonical (.arr (xs.map write).toArray) = .arr (xs.map fun x => canonical (write x)).toArray :=
  by simp

/-- What one key signed reads back from its rebuilt document. -/
theorem readEntry_canonical (path : String) (entry : InterchangeEntry) :
    readEntry path (canonical (entryJson entry)) = .ok entry := by
  have distinct : ([("pubkey", bytesJson entry.pubkey.bytes),
      ("signed_blocks", Json.arr (entry.signedBlocks.map blockJson).toArray),
      ("signed_attestations", Json.arr (entry.signedAttestations.map attestationJson).toArray)] :
        List (String × Json)).Pairwise fun a b => a.1 ≠ b.1 := by simp
  have pubkey := Base.Json.getObjVal?_canonical_mkObj distinct
    (name := "pubkey") (value := bytesJson entry.pubkey.bytes) (by simp)
  have blocks := Base.Json.getObjVal?_canonical_mkObj distinct (name := "signed_blocks")
    (value := Json.arr (entry.signedBlocks.map blockJson).toArray) (by simp)
  have attestations := Base.Json.getObjVal?_canonical_mkObj distinct
    (name := "signed_attestations")
    (value := Json.arr (entry.signedAttestations.map attestationJson).toArray) (by simp)
  simp only [readEntry, entryJson, field, pubkey, blocks, attestations, canonical_bytesJson,
    readBytes_bytesJson, canonical_arr_map,
    readArray_arr _ readBlock (fun b => canonical (blockJson b)) readBlock_canonical,
    readArray_arr _ readAttestation (fun a => canonical (attestationJson a))
      readAttestation_canonical,
    bind, Except.bind, pure, Except.pure]

/-- An interchange file reads back from the rebuilt document of the file that it writes. -/
theorem ofJson_canonical (interchange : Interchange) :
    ofJson (canonical interchange.toJson) = .ok interchange := by
  have metadataDistinct : ([("interchange_format_version", Json.str INTERCHANGE_FORMAT_VERSION),
      ("genesis_validators_root", bytesJson interchange.genesisValidatorsRoot)] :
        List (String × Json)).Pairwise fun a b => a.1 ≠ b.1 := by simp
  have version := Base.Json.getObjVal?_canonical_mkObj metadataDistinct
    (name := "interchange_format_version") (value := Json.str INTERCHANGE_FORMAT_VERSION)
    (by simp)
  have root := Base.Json.getObjVal?_canonical_mkObj metadataDistinct
    (name := "genesis_validators_root") (value := bytesJson interchange.genesisValidatorsRoot)
    (by simp)
  have distinct : ([("metadata", Json.mkObj [
      ("interchange_format_version", Json.str INTERCHANGE_FORMAT_VERSION),
      ("genesis_validators_root", bytesJson interchange.genesisValidatorsRoot)]),
      ("data", Json.arr (interchange.data.map entryJson).toArray)] :
        List (String × Json)).Pairwise fun a b => a.1 ≠ b.1 := by simp
  have metadata := Base.Json.getObjVal?_canonical_mkObj distinct (name := "metadata")
    (value := Json.mkObj [
      ("interchange_format_version", Json.str INTERCHANGE_FORMAT_VERSION),
      ("genesis_validators_root", bytesJson interchange.genesisValidatorsRoot)]) (by simp)
  have data := Base.Json.getObjVal?_canonical_mkObj distinct (name := "data")
    (value := Json.arr (interchange.data.map entryJson).toArray) (by simp)
  simp only [ofJson, toJson, field, metadata, data, version, root, Base.Json.canonical_str,
    readString, canonical_bytesJson, readBytes_bytesJson, canonical_arr_map,
    readArray_arr _ readEntry (fun e => canonical (entryJson e)) readEntry_canonical,
    bind, Except.bind, pure, Except.pure]
  simp

end Interchange

/-! ## Records -/

/-- Recording a vote of a key adds it after the votes of that key. -/
theorem attestationsOf_recordAttestation (interchange : Interchange) (pubkey : BLSPubkey)
    (sourceEpoch targetEpoch : Epoch) (signingRoot : Root) :
    (interchange.recordAttestation pubkey sourceEpoch targetEpoch signingRoot).attestationsOf
        pubkey =
      interchange.attestationsOf pubkey ++
          [{ sourceEpoch, targetEpoch, signingRoot := some signingRoot }] := by
  simp [Interchange.attestationsOf, Interchange.recordAttestation, List.filter_append]

/-- Recording a block of a key adds it after the blocks of that key. -/
theorem blocksOf_recordBlock (interchange : Interchange) (pubkey : BLSPubkey) (slot : Slot)
    (signingRoot : Root) :
    (interchange.recordBlock pubkey slot signingRoot).blocksOf pubkey =
      interchange.blocksOf pubkey ++ [{ slot, signingRoot := some signingRoot }] := by
  simp [Interchange.blocksOf, Interchange.recordBlock, List.filter_append]

/-- Recording a block of a key leaves the blocks of every other key as they were. -/
theorem blocksOf_recordBlock_of_ne {record : Interchange} {pubkey other : BLSPubkey}
    {slot : Slot} {root : Root} (differ : other ≠ pubkey) :
    (record.recordBlock pubkey slot root).blocksOf other = record.blocksOf other := by
  simp [Interchange.blocksOf, Interchange.recordBlock, List.filter_append, Ne.symm differ]

/-- Recording a vote of a key leaves the votes of every other key as they were. -/
theorem attestationsOf_recordAttestation_of_ne {record : Interchange} {pubkey other : BLSPubkey}
    {source target : Epoch} {root : Root} (differ : other ≠ pubkey) :
    (record.recordAttestation pubkey source target root).attestationsOf other =
      record.attestationsOf other := by
  simp [Interchange.attestationsOf, Interchange.recordAttestation, List.filter_append,
    Ne.symm differ]

/-- Recording a block leaves the votes of every key as they were. -/
theorem attestationsOf_recordBlock {record : Interchange} {pubkey other : BLSPubkey}
    {slot : Slot} {root : Root} :
    (record.recordBlock pubkey slot root).attestationsOf other = record.attestationsOf other := by
  simp [Interchange.attestationsOf, Interchange.recordBlock, List.filter_append]

/-- Recording a vote leaves the blocks of every key as they were. -/
theorem blocksOf_recordAttestation {record : Interchange} {pubkey other : BLSPubkey}
    {source target : Epoch} {root : Root} :
    (record.recordAttestation pubkey source target root).blocksOf other =
      record.blocksOf other := by
  simp [Interchange.blocksOf, Interchange.recordAttestation, List.filter_append]

/-- A vote is a vote of a key exactly when an entry of that key holds it. -/
theorem mem_attestationsOf {interchange : Interchange} {pubkey : BLSPubkey}
    {attestation : SignedAttestationRecord} :
    attestation ∈ interchange.attestationsOf pubkey ↔
      ∃ entry ∈ interchange.data, entry.pubkey = pubkey ∧
        attestation ∈ entry.signedAttestations := by
  simp [Interchange.attestationsOf, and_assoc]

/-- A block is a block of a key exactly when an entry of that key holds it. -/
theorem mem_blocksOf {interchange : Interchange} {pubkey : BLSPubkey}
    {block : SignedBlockRecord} :
    block ∈ interchange.blocksOf pubkey ↔
      ∃ entry ∈ interchange.data, entry.pubkey = pubkey ∧ block ∈ entry.signedBlocks := by
  simp [Interchange.blocksOf, and_assoc]

/-- The entries that name the keys of a list hold all the blocks of each of those keys. -/
theorem blocksOf_entriesOf {interchange : Interchange} {keys : List BLSPubkey}
    {pubkey : BLSPubkey} (kept : pubkey ∈ keys) :
    (interchange.entriesOf keys).blocksOf pubkey = interchange.blocksOf pubkey := by
  simp only [Interchange.blocksOf, Interchange.entriesOf, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro entry _
  by_cases same : entry.pubkey = pubkey
  · simp [same, kept]
  · simp [same]

/-- The entries that name the keys of a list hold all the votes of each of those keys. -/
theorem attestationsOf_entriesOf {interchange : Interchange} {keys : List BLSPubkey}
    {pubkey : BLSPubkey} (kept : pubkey ∈ keys) :
    (interchange.entriesOf keys).attestationsOf pubkey = interchange.attestationsOf pubkey := by
  simp only [Interchange.attestationsOf, Interchange.entriesOf, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro entry _
  by_cases same : entry.pubkey = pubkey
  · simp [same, kept]
  · simp [same]

/-- Rechecking a recorded block passes exactly when no earlier block conflicts with it. -/
theorem checkBlock_recordBlock_eq_ok_iff {interchange : Interchange} {pubkey : BLSPubkey}
    {slot : Slot} {root : Root} :
    -- The check of the block, after it is recorded, passes.
    (interchange.recordBlock pubkey slot root).checkBlock pubkey slot root = .ok () ↔
      -- No block recorded before it conflicts with it.
      ∀ block ∈ interchange.blocksOf pubkey, block.conflictsWith slot root = false := by
  rw [checkBlock_eq_ok_iff, blocksOf_recordBlock]
  constructor
  · rintro ⟨clear, -⟩ block member
    exact clear block (List.mem_append_left _ member)
  · intro clear
    refine ⟨?_, .inr ⟨{ slot := slot, signingRoot := some root },
      List.mem_append_right _ List.mem_cons_self, UInt64.le_refl _⟩⟩
    intro block member
    rcases List.mem_append.mp member with earlier | self
    · exact clear block earlier
    · rcases List.mem_singleton.mp self with rfl
      simp [SignedBlockRecord.conflictsWith]

/-- After a block is recorded, a block at its slot with another signing root is refused. -/
theorem checkBlock_recordBlock_eq_error_of_root_ne {interchange : Interchange}
    -- The validator key, the slot, the recorded signing root and the new one.
    {pubkey : BLSPubkey} {slot : Slot} {root newRoot : Root}
    -- The new block has another signing root.
    (differ : root ≠ newRoot) :
    -- The check of the new block fails as a slashable block at the slot.
    (interchange.recordBlock pubkey slot root).checkBlock pubkey slot newRoot =
      .error (.slashableBlock slot) :=
  checkBlock_eq_error_of_conflictsWith
    (by rw [blocksOf_recordBlock]; exact List.mem_append_right _ List.mem_cons_self)
    (by simp [SignedBlockRecord.conflictsWith, differ])

/-- Rechecking a recorded vote passes exactly when no earlier vote is slashable with it. -/
theorem checkAttestation_recordAttestation_eq_ok_iff {interchange : Interchange}
    {pubkey : BLSPubkey} {source target : Epoch} {root : Root} :
    -- The check of the vote, after it is recorded, passes.
    (interchange.recordAttestation pubkey source target root).checkAttestation
        pubkey source target root = .ok () ↔
      -- No vote recorded before it is slashable with it.
      ∀ att ∈ interchange.attestationsOf pubkey,
        att.isSlashableWith source target root = false := by
  rw [checkAttestation_eq_ok_iff, attestationsOf_recordAttestation]
  constructor
  · rintro ⟨clear, -, -⟩ att member
    exact clear att (List.mem_append_left _ member)
  · intro clear
    refine ⟨?_,
      .inr ⟨{ sourceEpoch := source, targetEpoch := target, signingRoot := some root },
        List.mem_append_right _ List.mem_cons_self, UInt64.le_refl _⟩,
      .inr (.inr ?_)⟩
    · intro att member
      rcases List.mem_append.mp member with earlier | self
      · exact clear att earlier
      · rcases List.mem_singleton.mp self with rfl
        simp [SignedAttestationRecord.isSlashableWith]
    · simp [isRepeatAttestation]

/-- After a vote is recorded, a vote with its target epoch and another signing root is refused. -/
theorem checkAttestation_recordAttestation_eq_error_of_root_ne {interchange : Interchange}
    -- The validator key and the recorded vote.
    {pubkey : BLSPubkey} {source target : Epoch} {root : Root}
    -- The new vote, with any source epoch and the same target epoch.
    {newSource : Epoch} {newRoot : Root}
    -- The new vote has another signing root.
    (differ : root ≠ newRoot) :
    -- The check of the new vote fails as a slashable vote, with its own epochs.
    (interchange.recordAttestation pubkey source target root).checkAttestation
        pubkey newSource target newRoot = .error (.slashableAttestation newSource target) :=
  checkAttestation_eq_error_of_isSlashableWith
    (by rw [attestationsOf_recordAttestation]; exact List.mem_append_right _ List.mem_cons_self)
    (SignedAttestationRecord.isSlashableWith_eq_true_iff.mpr (.inl ⟨rfl, by simpa using differ⟩))

/-- After a vote is recorded, a vote that surrounds it or that it surrounds is refused. -/
theorem checkAttestation_recordAttestation_eq_error_of_surround {interchange : Interchange}
    -- The validator key and the recorded vote.
    {pubkey : BLSPubkey} {source target : Epoch} {root : Root}
    -- The new vote.
    {newSource newTarget : Epoch} {newRoot : Root}
    -- The new vote surrounds the recorded vote, or the recorded vote surrounds it.
    (surround : newSource < source ∧ target < newTarget ∨ source < newSource ∧ newTarget < target) :
    -- The check of the new vote fails as a slashable vote, with its own epochs.
    (interchange.recordAttestation pubkey source target root).checkAttestation
        pubkey newSource newTarget newRoot =
      .error (.slashableAttestation newSource newTarget) :=
  checkAttestation_eq_error_of_isSlashableWith
    (by rw [attestationsOf_recordAttestation]; exact List.mem_append_right _ List.mem_cons_self)
    (SignedAttestationRecord.isSlashableWith_eq_true_iff.mpr (.inr surround))

/-! ## A signer's history -/

/-- A signer of votes: each vote of a key is checked against the record, then recorded.

A function gives the signing root of a vote, so the statements below hold for any one. -/
def signAttestations (signingRootOf : AttestationData → Root) (pubkey : BLSPubkey) :
    Interchange → List AttestationData → Except SlashingProtectionError Interchange
  | interchange, [] => .ok interchange
  | interchange, data :: rest => do
    interchange.checkAttestation pubkey data.source.epoch data.target.epoch (signingRootOf data)
    signAttestations signingRootOf pubkey
      (interchange.recordAttestation pubkey data.source.epoch data.target.epoch
        (signingRootOf data)) rest

/-- A signer of blocks: each block header of a key is checked against the record, then recorded.

A function gives the signing root of a header, so the statements below hold for any one. -/
def signBlocks (signingRootOf : BeaconBlockHeader → Root) (pubkey : BLSPubkey) :
    Interchange → List BeaconBlockHeader → Except SlashingProtectionError Interchange
  | interchange, [] => .ok interchange
  | interchange, header :: rest => do
    interchange.checkBlock pubkey header.slot (signingRootOf header)
    signBlocks signingRootOf pubkey
      (interchange.recordBlock pubkey header.slot (signingRootOf header)) rest

/-- Each vote that a signer signs passed its check against a record that holds its starting one. -/
theorem checked_of_signAttestations {signingRootOf : AttestationData → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {votes : List AttestationData}
    (signed : signAttestations signingRootOf pubkey start votes = .ok finish) :
    ∀ data ∈ votes, ∃ record : Interchange,
      (∀ attestation ∈ start.attestationsOf pubkey, attestation ∈ record.attestationsOf pubkey) ∧
      record.checkAttestation pubkey data.source.epoch data.target.epoch (signingRootOf data) =
        .ok () := by
  induction votes generalizing start with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨checked, later⟩ := bind_unit_ok_iff.mp signed
    intro data member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨start, fun _ kept => kept, checked⟩
    · obtain ⟨record, holds, check⟩ := ih later data member
      refine ⟨record, fun attestation kept => holds attestation ?_, check⟩
      rw [attestationsOf_recordAttestation]
      exact List.mem_append_left _ kept

/-- Each block that a signer signs passed its check against a record that holds its starting one. -/
theorem checked_of_signBlocks {signingRootOf : BeaconBlockHeader → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {headers : List BeaconBlockHeader}
    (signed : signBlocks signingRootOf pubkey start headers = .ok finish) :
    ∀ header ∈ headers, ∃ record : Interchange,
      (∀ block ∈ start.blocksOf pubkey, block ∈ record.blocksOf pubkey) ∧
      record.checkBlock pubkey header.slot (signingRootOf header) = .ok () := by
  induction headers generalizing start with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨checked, later⟩ := bind_unit_ok_iff.mp signed
    intro header member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨start, fun _ kept => kept, checked⟩
    · obtain ⟨record, holds, check⟩ := ih later header member
      refine ⟨record, fun block kept => holds block ?_, check⟩
      rw [blocksOf_recordBlock]
      exact List.mem_append_left _ kept

/-- Two votes slashable either way round have one root, if the record check passed. -/
theorem root_eq_of_isSlashableWith_eq_false {earlier later : AttestationData}
    {earlierRoot laterRoot : Root}
    -- The record of the earlier vote, with its root, is not slashable with the later vote.
    (passed :
      ({ sourceEpoch := earlier.source.epoch
         targetEpoch := earlier.target.epoch
         signingRoot := some earlierRoot } :
      SignedAttestationRecord).isSlashableWith later.source.epoch later.target.epoch
        laterRoot = false)
    -- The two votes are slashable, in one order or the other.
    (slashable : isSlashableAttestationData earlier later = true ∨
      isSlashableAttestationData later earlier = true) :
    -- The two roots are equal.
    earlierRoot = laterRoot := by
  apply Classical.byContradiction
  intro distinct
  simp only [SignedAttestationRecord.isSlashableWith, Bool.or_eq_false_iff] at passed
  obtain ⟨⟨double, around⟩, inside⟩ := passed
  simp only [isSlashableAttestationData, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, decide_eq_true_eq] at slashable
  rcases slashable with (⟨_, same⟩ | ⟨below, above⟩) | (⟨_, same⟩ | ⟨below, above⟩)
  · simp [same, distinct] at double
  · simp [below, above] at inside
  · simp [same, distinct] at double
  · simp [below, above] at around

/-- Two votes slashable either way round have one signing root, if the record check passed. -/
theorem signingRoot_eq_of_isSlashableWith_eq_false {signingRootOf : AttestationData → Root}
    {earlier later : AttestationData}
    -- The record of the earlier vote is not slashable with the later vote.
    (passed :
      ({ sourceEpoch := earlier.source.epoch
         targetEpoch := earlier.target.epoch
         signingRoot := some (signingRootOf earlier) } :
      SignedAttestationRecord).isSlashableWith later.source.epoch later.target.epoch
        (signingRootOf later) = false)
    -- The two votes are slashable, in one order or the other.
    (slashable : isSlashableAttestationData earlier later = true ∨
      isSlashableAttestationData later earlier = true) :
    -- The two votes have one signing root.
    signingRootOf earlier = signingRootOf later :=
  root_eq_of_isSlashableWith_eq_false passed slashable

/-- A record without a signing root that a check passed is not slashable with the new vote.

The check counts such a record as a different vote from every new vote, so it refuses a double vote.
-/
theorem isSlashableAttestationData_eq_false_of_isSlashableWith_none
    {old data : AttestationData} {root : Root}
    -- The record of the old vote, without a root, is not slashable with the new vote `data`.
    (passed :
      ({ sourceEpoch := old.source.epoch
         targetEpoch := old.target.epoch
         signingRoot := none } : SignedAttestationRecord).isSlashableWith
      data.source.epoch data.target.epoch root = false) :
    -- The two votes are not slashable, in either order.
    isSlashableAttestationData old data = false ∧ isSlashableAttestationData data old = false := by
  have unrooted : ((none : Option Root) != some root) = true := by simp
  simp only [SignedAttestationRecord.isSlashableWith, unrooted, Bool.and_true, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, Bool.and_eq_false_iff, decide_eq_false_iff_not] at passed
  obtain ⟨⟨targets, around⟩, inside⟩ := passed
  simp only [isSlashableAttestationData, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_false_iff_not]
  exact ⟨⟨.inr targets, inside⟩, ⟨.inr (Ne.symm targets), around⟩⟩

/-! ## A file that drops older messages

A file may keep only the latest messages of a key, and drop the older ones.

A complete record may prune its older messages in the same way.

The EIP's advice for complete databases suggests such pruning on import, as one way to avoid a gap.

Pruning keeps one or more of the records, all taken from the full record.

Each dropped block has a slot below every kept one.

Each dropped vote has a source at most, and a target below, those of every kept vote.

Pruning only adds refusals, since the least kept slot and epochs can only rise.
-/

/-- The least value of a field over a list that is not empty is the field of one of its members. -/
private theorem exists_min?_map_eq {α : Type} {xs : List α} (field : α → UInt64)
    (nonempty : xs ≠ []) : ∃ x ∈ xs, (xs.map field).min? = some (field x) := by
  cases least : (xs.map field).min? with
  | none => simp_all
  | some value =>
    obtain ⟨x, member, rfl⟩ := List.mem_map.mp (List.min?_mem least)
    exact ⟨x, member, rfl⟩

/-- If each recorded block is after a slot, so is a block that passes the second condition.

The record holds one or more blocks. -/
theorem lt_slot_of_checkBlockSlot {blocks : List SignedBlockRecord} {old slot : Slot}
    {signingRoot : Root} (nonempty : blocks ≠ []) (older : ∀ block ∈ blocks, old < block.slot)
    (passed : checkBlockSlot blocks slot signingRoot = .ok ()) : old < slot := by
  obtain ⟨least, kept, isLeast⟩ := exists_min?_map_eq SignedBlockRecord.slot nonempty
  rcases checkBlockSlot_eq_ok_iff.mp passed _ isLeast with after | repeated
  · exact UInt64.lt_trans (older least kept) after
  · -- A repeat has the slot of a recorded block.
    obtain ⟨block, kept, same⟩ := List.any_eq_true.mp repeated
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact same.1 ▸ older block kept

/-- If each recorded source is at least an epoch, so is a source that passes the fourth condition.

The record holds one or more votes. -/
theorem le_sourceEpoch_of_checkSourceEpoch {attestations : List SignedAttestationRecord}
    {old sourceEpoch : Epoch} (nonempty : attestations ≠ [])
    (older : ∀ attestation ∈ attestations, old ≤ attestation.sourceEpoch)
    (passed : checkSourceEpoch attestations sourceEpoch = .ok ()) : old ≤ sourceEpoch := by
  obtain ⟨least, kept, isLeast⟩ :=
    exists_min?_map_eq SignedAttestationRecord.sourceEpoch nonempty
  exact UInt64.le_trans (older least kept) (checkSourceEpoch_eq_ok_iff.mp passed _ isLeast)

/-- If each recorded target is after an epoch, so is a target that passes the fifth condition.

The record holds one or more votes. -/
theorem lt_targetEpoch_of_checkTargetEpoch {attestations : List SignedAttestationRecord}
    {old sourceEpoch targetEpoch : Epoch} {signingRoot : Root} (nonempty : attestations ≠ [])
    (older : ∀ attestation ∈ attestations, old < attestation.targetEpoch)
    (passed : checkTargetEpoch attestations sourceEpoch targetEpoch signingRoot = .ok ()) :
    old < targetEpoch := by
  obtain ⟨least, kept, isLeast⟩ :=
    exists_min?_map_eq SignedAttestationRecord.targetEpoch nonempty
  rcases checkTargetEpoch_eq_ok_iff.mp passed _ isLeast with after | repeated
  · exact UInt64.lt_trans (older least kept) after
  · -- A repeat has the target of a recorded vote.
    obtain ⟨attestation, kept, same⟩ := List.any_eq_true.mp repeated
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact same.1.2 ▸ older attestation kept

/-- A vote is not slashable with a newer vote, in either order.

The newer vote has a source at least, and a target after, those of the older one. -/
theorem isSlashableAttestationData_eq_false_of_le_of_lt {old data : AttestationData}
    (source : old.source.epoch ≤ data.source.epoch)
    (target : old.target.epoch < data.target.epoch) :
    isSlashableAttestationData old data = false ∧ isSlashableAttestationData data old = false := by
  have notAbove : ¬data.source.epoch < old.source.epoch := UInt64.not_lt.mpr source
  have notBelow : ¬data.target.epoch < old.target.epoch :=
    UInt64.not_lt.mpr (UInt64.le_of_lt target)
  simp [isSlashableAttestationData, UInt64.ne_of_lt target, (UInt64.ne_of_lt target).symm,
    notAbove, notBelow]

/-- A block that passes the pruned records of a key passes all its records.

The kept records come from the full record.

Pruning keeps one or more of the records, and each dropped record has a slot below every kept one.
-/
theorem checkBlockSigning_of_prune {blocks kept : List SignedBlockRecord} {slot : Slot}
    {root : Root}
    -- Each kept record is a record of the key.
    (subset : kept ⊆ blocks)
    -- Pruning keeps one or more records, such as the latest one.
    (nonempty : kept ≠ [])
    -- Each dropped record is at a slot below every kept record.
    (older : ∀ block ∈ blocks, block ∉ kept → ∀ newer ∈ kept, block.slot < newer.slot)
    -- The block passes the first two conditions against the kept records.
    (passed : checkBlockSigning kept slot root = .ok ()) :
    -- It passes them against all the records.
    checkBlockSigning blocks slot root = .ok () := by
  obtain ⟨clear, bound⟩ := checkBlockSigning_eq_ok_iff.mp passed
  -- A dropped record is at a slot below the block.
  have later : ∀ block ∈ blocks, block ∉ kept → block.slot < slot := fun block member dropped =>
    lt_slot_of_checkBlockSlot nonempty (older block member dropped)
      (checkBlockSlot_eq_ok_iff.mpr bound)
  refine checkBlockSigning_eq_ok_iff.mpr ⟨fun block member => ?_, fun minimum computed => ?_⟩
  · by_cases isKept : block ∈ kept
    · exact clear block isKept
    · simp [SignedBlockRecord.conflictsWith, UInt64.ne_of_lt (later block member isKept)]
  · -- The least slot of all the records is at most the least kept slot.
    obtain ⟨-, least⟩ := (min?_map_eq_some_iff SignedBlockRecord.slot).mp computed
    obtain ⟨first, firstKept, isLeast⟩ := exists_min?_map_eq SignedBlockRecord.slot nonempty
    rcases bound _ isLeast with after | repeated
    · exact .inl (UInt64.lt_of_le_of_lt (least first (subset firstKept)) after)
    · obtain ⟨block, isKept, same⟩ := List.any_eq_true.mp repeated
      exact .inr (List.any_eq_true.mpr ⟨block, subset isKept, same⟩)

/-- A vote that passes the pruned records of a key passes all its records.

It needs kept votes that come from the full record.

It also needs one or more kept votes.

Each dropped vote must have a source at most, and a target below, those of every kept vote. -/
theorem checkAttestationSigning_of_prune {votes kept : List SignedAttestationRecord}
    {source target : Epoch} {root : Root}
    -- Each kept record is a record of the key.
    (subset : kept ⊆ votes)
    -- Pruning keeps one or more records, such as the latest one.
    (nonempty : kept ≠ [])
    -- Each dropped record is older than every kept record in both epochs.
    (older : ∀ vote ∈ votes, vote ∉ kept → ∀ newer ∈ kept,
      vote.sourceEpoch ≤ newer.sourceEpoch ∧ vote.targetEpoch < newer.targetEpoch)
    -- The vote passes the last three conditions against the kept records.
    (passed : checkAttestationSigning kept source target root = .ok ()) :
    -- It passes them against all the records.
    checkAttestationSigning votes source target root = .ok () := by
  obtain ⟨clear, sourceBound, targetBound⟩ := checkAttestationSigning_eq_ok_iff.mp passed
  -- A dropped record has a source at most, and a target below, those of the vote.
  have above : ∀ vote ∈ votes, vote ∉ kept → vote.sourceEpoch ≤ source :=
    fun vote member dropped => le_sourceEpoch_of_checkSourceEpoch nonempty
      (fun newer isKept => (older vote member dropped newer isKept).1)
      (checkSourceEpoch_eq_ok_iff.mpr sourceBound)
  have after : ∀ vote ∈ votes, vote ∉ kept → vote.targetEpoch < target :=
    fun vote member dropped => lt_targetEpoch_of_checkTargetEpoch nonempty
      (fun newer isKept => (older vote member dropped newer isKept).2)
      (checkTargetEpoch_eq_ok_iff.mpr targetBound)
  refine checkAttestationSigning_eq_ok_iff.mpr
    ⟨fun vote member => ?_, fun minimum computed => ?_, fun minimum computed => ?_⟩
  · by_cases isKept : vote ∈ kept
    · exact clear vote isKept
    · have notAbove : ¬source < vote.sourceEpoch :=
        UInt64.not_lt.mpr (above vote member isKept)
      have notBelow : ¬target < vote.targetEpoch :=
        UInt64.not_lt.mpr (UInt64.le_of_lt (after vote member isKept))
      simp [SignedAttestationRecord.isSlashableWith, UInt64.ne_of_lt (after vote member isKept),
        notAbove, notBelow]
  · -- The least source of all the records is at most the least kept source.
    obtain ⟨-, least⟩ := (min?_map_eq_some_iff SignedAttestationRecord.sourceEpoch).mp computed
    obtain ⟨first, firstKept, isLeast⟩ :=
      exists_min?_map_eq SignedAttestationRecord.sourceEpoch nonempty
    exact UInt64.le_trans (least first (subset firstKept)) (sourceBound _ isLeast)
  · -- The least target of all the records is at most the least kept target.
    obtain ⟨-, least⟩ := (min?_map_eq_some_iff SignedAttestationRecord.targetEpoch).mp computed
    obtain ⟨first, firstKept, isLeast⟩ :=
      exists_min?_map_eq SignedAttestationRecord.targetEpoch nonempty
    rcases targetBound _ isLeast with later | repeated
    · exact .inl (UInt64.lt_of_le_of_lt (least first (subset firstKept)) later)
    · obtain ⟨vote, isKept, same⟩ := List.any_eq_true.mp repeated
      exact .inr (List.any_eq_true.mpr ⟨vote, subset isKept, same⟩)

/-! ## Imports with the minimal strategy

An import keeps only the greatest slot and epochs of each key.
-/

/-- A slot limit covers a slot when it exists and is at least that slot. -/
private abbrev CoversSlot (limit : Option Slot) (slot : Slot) : Prop :=
  ∃ maximum, limit = some maximum ∧ slot ≤ maximum

/-- Epoch limits cover a vote when they exist and are at least its source and its target. -/
private abbrev CoversEpochs (limits : Option (Epoch × Epoch))
    (attestation : SignedAttestationRecord) : Prop :=
  ∃ source target, limits = some (source, target) ∧
    attestation.sourceEpoch ≤ source ∧ attestation.targetEpoch ≤ target

/-- The slot limit of a key in a map of limits, none when the key has none. -/
private def slotLimit (limits : Std.TreeMap BLSPubkey (Option Slot × Option (Epoch × Epoch)))
    (key : BLSPubkey) : Option Slot :=
  (limits.getD key (none, none)).1

/-- The epoch limits of a key in a map of limits, none when the key has none. -/
private def epochLimits (limits : Std.TreeMap BLSPubkey (Option Slot × Option (Epoch × Epoch)))
    (key : BLSPubkey) : Option (Epoch × Epoch) :=
  (limits.getD key (none, none)).2

/-- The slot limit of a key covers each of its blocks. -/
private theorem coversSlot_limits {record : Interchange} {key : BLSPubkey}
    {old : SignedBlockRecord} (member : old ∈ record.blocksOf key) :
    CoversSlot (slotLimit record.limits key) old.slot := by
  obtain ⟨entry, kept, same, signed⟩ := mem_blocksOf.mp member
  have exact := Interchange.exactLimits_limits record key
  have held : Interchange.HoldsBlockSlot record.data key old.slot :=
    ⟨entry, kept, same, old, signed, rfl⟩
  unfold slotLimit
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases found : record.limits[key]? with
  | none => exact absurd same (exact.absent found entry kept)
  | some value =>
    obtain ⟨slots, epochs⟩ := value
    cases slots with
    | none => exact absurd held (exact.noSlot _ found _)
    | some limit => exact ⟨limit, rfl, (exact.slot _ _ found).2 _ held⟩

/-- The epoch limits of a key cover each of its votes. -/
private theorem coversEpochs_limits {record : Interchange} {key : BLSPubkey}
    {old : SignedAttestationRecord} (member : old ∈ record.attestationsOf key) :
    CoversEpochs (epochLimits record.limits key) old := by
  obtain ⟨entry, kept, same, signed⟩ := mem_attestationsOf.mp member
  have exact := Interchange.exactLimits_limits record key
  have source : Interchange.HoldsSourceEpoch record.data key old.sourceEpoch :=
    ⟨entry, kept, same, old, signed, rfl⟩
  have target : Interchange.HoldsTargetEpoch record.data key old.targetEpoch :=
    ⟨entry, kept, same, old, signed, rfl⟩
  unfold epochLimits
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases found : record.limits[key]? with
  | none => exact absurd same (exact.absent found entry kept)
  | some value =>
    obtain ⟨slots, epochs⟩ := value
    cases epochs with
    | none => exact absurd source ((exact.noEpochs _ found).1 _)
    | some limits =>
      have bounds := exact.epochs _ _ _ found
      exact ⟨limits.1, limits.2, rfl, bounds.1.2 _ source, bounds.2.2 _ target⟩

/-- The blocks of a key after compaction are exactly its slot limit, without a root. -/
private theorem blocksOf_toMinimal {record : Interchange} {key : BLSPubkey} {maximum : Slot}
    (limit : slotLimit record.limits key = some maximum) :
    ∀ block, block ∈ record.toMinimal.blocksOf key ↔
      block = { slot := maximum, signingRoot := none } := by
  unfold slotLimit at limit
  rw [Std.TreeMap.getD_eq_getD_getElem?] at limit
  rw [Interchange.blocksOf_toMinimal_eq record key, limit]
  simp

/-- The votes of a key after compaction are exactly its epoch limits, without a root. -/
private theorem attestationsOf_toMinimal {record : Interchange} {key : BLSPubkey}
    {source target : Epoch} (limits : epochLimits record.limits key = some (source, target)) :
    ∀ attestation, attestation ∈ record.toMinimal.attestationsOf key ↔
      attestation = { sourceEpoch := source, targetEpoch := target, signingRoot := none } := by
  unfold epochLimits at limits
  rw [Std.TreeMap.getD_eq_getD_getElem?] at limits
  rw [Interchange.attestationsOf_toMinimal_eq record key, limits]
  simp

/-- The least value of a field over a list where it is constant is that value. -/
private theorem minimum_of_constant {α : Type} {xs : List α} (field : α → UInt64)
    {value : UInt64} (present : ∃ x ∈ xs, field x = value)
    (same : ∀ x ∈ xs, field x = value) : (xs.map field).min? = some value := by
  apply List.min?_eq_some_iff.mpr
  refine ⟨List.mem_map.mpr present, ?_⟩
  intro y mapped
  obtain ⟨x, kept, rfl⟩ := List.mem_map.mp mapped
  rw [same x kept]
  exact UInt64.le_refl _

/-- After compaction, a block that passes the second condition is after every block of the key. -/
private theorem lt_slot_of_toMinimal {record : Interchange} {key : BLSPubkey}
    {slot : Slot} {root : Root} {old : SignedBlockRecord}
    (passed : checkBlockSlot (record.toMinimal.blocksOf key) slot root = .ok ())
    (member : old ∈ record.blocksOf key) : old.slot < slot := by
  obtain ⟨maximum, limit, bound⟩ := coversSlot_limits member
  have shape := blocksOf_toMinimal limit
  have minimum : minBlockSlot (record.toMinimal.blocksOf key) = some maximum :=
    minimum_of_constant SignedBlockRecord.slot ⟨_, (shape _).mpr rfl, rfl⟩
      (fun block member => by rw [(shape block).mp member])
  -- The limit has no signing root, so it cannot make an old block a permitted repeat.
  have repeated : isRepeatBlock (record.toMinimal.blocksOf key) slot root = false := by
    simp only [isRepeatBlock, List.any_eq_false]
    intro block member
    rw [(shape block).mp member]
    simp
  have after := checkBlockSlot_eq_ok_iff.mp passed maximum minimum
  simp only [repeated, Bool.false_eq_true, or_false] at after
  have bound := UInt64.le_iff_toNat_le.mp bound
  have after := UInt64.lt_iff_toNat_lt.mp after
  exact UInt64.lt_iff_toNat_lt.mpr (by omega)

/-- After compaction, a vote that passes the last two conditions is after every vote of the key.

Its source is at least, and its target after, those of each vote. -/
private theorem epochs_of_toMinimal {record : Interchange} {key : BLSPubkey}
    {source target : Epoch} {root : Root} {old : SignedAttestationRecord}
    (sourcePassed : checkSourceEpoch (record.toMinimal.attestationsOf key) source = .ok ())
    (targetPassed : checkTargetEpoch (record.toMinimal.attestationsOf key) source target root =
      .ok ()) (member : old ∈ record.attestationsOf key) :
    old.sourceEpoch ≤ source ∧ old.targetEpoch < target := by
  -- The source and target limits may come from different votes of the key.
  obtain ⟨maxSource, maxTarget, limits, sourceBound, targetBound⟩ := coversEpochs_limits member
  have shape := attestationsOf_toMinimal limits
  have present := (shape ⟨maxSource, maxTarget, none⟩).mpr rfl
  have leastSource : minSourceEpoch (record.toMinimal.attestationsOf key) = some maxSource :=
    minimum_of_constant SignedAttestationRecord.sourceEpoch ⟨_, present, rfl⟩
      (fun vote member => by rw [(shape vote).mp member])
  have leastTarget : minTargetEpoch (record.toMinimal.attestationsOf key) = some maxTarget :=
    minimum_of_constant SignedAttestationRecord.targetEpoch ⟨_, present, rfl⟩
      (fun vote member => by rw [(shape vote).mp member])
  have repeated : isRepeatAttestation (record.toMinimal.attestationsOf key)
      source target root = false := by
    simp only [isRepeatAttestation, List.any_eq_false]
    intro vote member
    rw [(shape vote).mp member]
    simp
  have sourceAfter := checkSourceEpoch_eq_ok_iff.mp sourcePassed maxSource leastSource
  have targetAfter := checkTargetEpoch_eq_ok_iff.mp targetPassed maxTarget leastTarget
  simp only [repeated, Bool.false_eq_true, or_false] at targetAfter
  refine ⟨UInt64.le_trans sourceBound sourceAfter, ?_⟩
  have bound := UInt64.le_iff_toNat_le.mp targetBound
  have after := UInt64.lt_iff_toNat_lt.mp targetAfter
  exact UInt64.lt_iff_toNat_lt.mpr (by omega)

/-- A block after every recorded block passes the second condition. -/
private theorem blockSlot_of_all_lt {blocks : List SignedBlockRecord} {slot : Slot}
    {root : Root} (after : ∀ block ∈ blocks, block.slot < slot) :
    checkBlockSlot blocks slot root = .ok () := by
  apply checkBlockSlot_eq_ok_iff.mpr
  intro minimum computed
  obtain ⟨block, member, rfl⟩ := List.mem_map.mp (List.min?_mem computed)
  exact Or.inl (after block member)

/-- A vote with a source at least every recorded source passes the fourth condition. -/
private theorem sourceEpoch_of_all_le {votes : List SignedAttestationRecord} {source : Epoch}
    (after : ∀ vote ∈ votes, vote.sourceEpoch ≤ source) :
    checkSourceEpoch votes source = .ok () := by
  apply checkSourceEpoch_eq_ok_iff.mpr
  intro minimum computed
  obtain ⟨vote, member, rfl⟩ := List.mem_map.mp (List.min?_mem computed)
  exact after vote member

/-- A vote with a target after every recorded target passes the fifth condition. -/
private theorem targetEpoch_of_all_lt {votes : List SignedAttestationRecord}
    {source target : Epoch} {root : Root} (after : ∀ vote ∈ votes, vote.targetEpoch < target) :
    checkTargetEpoch votes source target root = .ok () := by
  apply checkTargetEpoch_eq_ok_iff.mpr
  intro minimum computed
  obtain ⟨vote, member, rfl⟩ := List.mem_map.mp (List.min?_mem computed)
  exact Or.inl (after vote member)

/-- The record before one import, as the held file and the file one after the other. -/
private theorem blocksOf_append {held file : Interchange} {key : BLSPubkey} :
    ({held with data := held.data ++ file.data} : Interchange).blocksOf key =
      held.blocksOf key ++ file.blocksOf key := by
  simp [Interchange.blocksOf, List.filter_append]

/-- The votes before one import, as those of the held file and then those of the file. -/
private theorem attestationsOf_append {held file : Interchange} {key : BLSPubkey} :
    ({held with data := held.data ++ file.data} : Interchange).attestationsOf key =
      held.attestationsOf key ++ file.attestationsOf key := by
  simp [Interchange.attestationsOf, List.filter_append]

/-- After one import, an accepted block is after every block of the held file and the file.

So the block meets conditions 1 and 2 of the held record and of the file. -/
theorem lt_slot_of_importFile {held file : Interchange} {key : BLSPubkey} {slot : Slot}
    {root : Root} (passed : (held.importFile file).checkBlock key slot root = .ok ()) :
    ∀ old ∈ held.blocksOf key ++ file.blocksOf key, old.slot < slot := by
  intro old member
  rw [← blocksOf_append] at member
  exact lt_slot_of_toMinimal (bind_unit_ok_iff.mp passed).2 member

/-- After one import, an accepted vote has a source at least each source of the two files. -/
theorem le_sourceEpoch_of_importFile {held file : Interchange} {key : BLSPubkey}
    {source target : Epoch} {root : Root}
    (passed : (held.importFile file).checkAttestation key source target root = .ok ()) :
    ∀ old ∈ held.attestationsOf key ++ file.attestationsOf key, old.sourceEpoch ≤ source := by
  intro old member
  rw [← attestationsOf_append] at member
  have checks := (bind_unit_ok_iff.mp (bind_unit_ok_iff.mp passed).2)
  exact (epochs_of_toMinimal checks.1 checks.2 member).1

/-- After one import, an accepted vote has a target after each target of the two files. -/
theorem lt_targetEpoch_of_importFile {held file : Interchange} {key : BLSPubkey}
    {source target : Epoch} {root : Root}
    (passed : (held.importFile file).checkAttestation key source target root = .ok ()) :
    ∀ old ∈ held.attestationsOf key ++ file.attestationsOf key, old.targetEpoch < target := by
  intro old member
  rw [← attestationsOf_append] at member
  have checks := (bind_unit_ok_iff.mp (bind_unit_ok_iff.mp passed).2)
  exact (epochs_of_toMinimal checks.1 checks.2 member).2

/-- A block after every recorded block passes the first two conditions. -/
theorem checkBlockSigning_of_all_lt {blocks : List SignedBlockRecord} {slot : Slot}
    {root : Root} (after : ∀ block ∈ blocks, block.slot < slot) :
    checkBlockSigning blocks slot root = .ok () := by
  refine checkBlockSigning_eq_ok_iff.mpr ⟨fun block member => ?_, ?_⟩
  · simp [SignedBlockRecord.conflictsWith, UInt64.ne_of_lt (after block member)]
  · exact checkBlockSlot_eq_ok_iff.mp (blockSlot_of_all_lt after)

/-- A vote with a source at least, and a target after, every recorded vote passes the last three.

No recorded vote has its target, and none surrounds it or is surrounded by it. -/
theorem checkAttestationSigning_of_all_le_of_all_lt {votes : List SignedAttestationRecord}
    {source target : Epoch} {root : Root} (above : ∀ vote ∈ votes, vote.sourceEpoch ≤ source)
    (after : ∀ vote ∈ votes, vote.targetEpoch < target) :
    checkAttestationSigning votes source target root = .ok () := by
  refine checkAttestationSigning_eq_ok_iff.mpr ⟨fun vote member => ?_,
    checkSourceEpoch_eq_ok_iff.mp (sourceEpoch_of_all_le above),
    checkTargetEpoch_eq_ok_iff.mp (targetEpoch_of_all_lt after)⟩
  have notAbove : ¬source < vote.sourceEpoch := UInt64.not_lt.mpr (above vote member)
  have notBelow : ¬target < vote.targetEpoch :=
    UInt64.not_lt.mpr (UInt64.le_of_lt (after vote member))
  simp [SignedAttestationRecord.isSlashableWith, UInt64.ne_of_lt (after vote member), notAbove,
    notBelow]

/-- After any sequence of imports, an accepted block meets conditions 1 and 2 of each input file.

The initial held file is included, and imported files may repeat or contain duplicate keys. -/
theorem checkBlockSigning_of_foldl_importFile {files : List Interchange} {held : Interchange}
    {key : BLSPubkey} {slot : Slot} {root : Root}
    (passed : (files.foldl Interchange.importFile held).checkBlock key slot root = .ok ()) :
    ∀ file ∈ held :: files, checkBlockSigning (file.blocksOf key) slot root = .ok () := by
  induction files generalizing held with
  | nil => simpa [Interchange.checkBlock] using passed
  | cons first rest ih =>
    have all := ih passed
    have current := lt_slot_of_importFile (all _ (List.mem_cons_self ..))
    intro file member
    rcases List.mem_cons.mp member with rfl | member
    · exact checkBlockSigning_of_all_lt fun old kept => current old (List.mem_append_left _ kept)
    rcases List.mem_cons.mp member with rfl | member
    · exact checkBlockSigning_of_all_lt fun old kept => current old (List.mem_append_right _ kept)
    · exact all file (List.mem_cons_of_mem _ member)

/-- After any sequence of imports, an accepted vote meets conditions 3, 4 and 5 of each input file.

The initial held file is included, and imported files may repeat or contain duplicate keys. -/
theorem checkAttestationSigning_of_foldl_importFile {files : List Interchange}
    {held : Interchange} {key : BLSPubkey} {source target : Epoch} {root : Root}
    (passed : (files.foldl Interchange.importFile held).checkAttestation key source target root =
      .ok ()) :
    ∀ file ∈ held :: files,
      checkAttestationSigning (file.attestationsOf key) source target root = .ok () := by
  induction files generalizing held with
  | nil => simpa [Interchange.checkAttestation] using passed
  | cons first rest ih =>
    have all := ih passed
    have above := le_sourceEpoch_of_importFile (all _ (List.mem_cons_self ..))
    have after := lt_targetEpoch_of_importFile (all _ (List.mem_cons_self ..))
    intro file member
    rcases List.mem_cons.mp member with rfl | member
    · exact checkAttestationSigning_of_all_le_of_all_lt
        (fun old kept => above old (List.mem_append_left _ kept))
        (fun old kept => after old (List.mem_append_left _ kept))
    rcases List.mem_cons.mp member with rfl | member
    · exact checkAttestationSigning_of_all_le_of_all_lt
        (fun old kept => above old (List.mem_append_right _ kept))
        (fun old kept => after old (List.mem_append_right _ kept))
    · exact all file (List.mem_cons_of_mem _ member)

/-- After one import, the record accepts a block only if the record before it accepts it. -/
theorem checkBlock_of_importFile {held file : Interchange} {pubkey : BLSPubkey} {slot : Slot}
    {root : Root} (passed : (held.importFile file).checkBlock pubkey slot root = .ok ()) :
    held.checkBlock pubkey slot root = .ok () :=
  checkBlockSigning_of_foldl_importFile (files := [file]) passed held (List.mem_cons_self ..)

/-- After one import, the record accepts a vote only if the record before it accepts it. -/
theorem checkAttestation_of_importFile {held file : Interchange} {pubkey : BLSPubkey}
    {source target : Epoch} {root : Root}
    (passed : (held.importFile file).checkAttestation pubkey source target root = .ok ()) :
    held.checkAttestation pubkey source target root = .ok () :=
  checkAttestationSigning_of_foldl_importFile (files := [file]) passed held
    (List.mem_cons_self ..)

/-! ## Imports of one chain -/

/-- A file is of the chain of a record exactly when the two genesis validators roots are equal. -/
@[simp] theorem Interchange.sameChain_iff {held file : Interchange} :
    held.sameChain file = true ↔ file.genesisValidatorsRoot = held.genesisValidatorsRoot := by
  simp [Interchange.sameChain]

/-- The check of the chain passes exactly when the root is the record's. -/
theorem Interchange.checkChain_eq_ok_iff {record : Interchange} {root : Root} :
    record.checkChain root = .ok () ↔ root = record.genesisValidatorsRoot :=
  ensure_ok_iff

/-- A root of another chain is refused with the root of the record, then the other root. -/
theorem Interchange.checkChain_wrongChain {record : Interchange} {root : Root}
    (other : root ≠ record.genesisValidatorsRoot) :
    record.checkChain root = .error (.wrongChain record.genesisValidatorsRoot root) := by
  simp [Interchange.checkChain, ensure, other]

/-- A file of another chain is refused with the two roots, so the signer keeps its record. -/
theorem importChecked_wrongChain {held file : Interchange}
    (other : file.genesisValidatorsRoot ≠ held.genesisValidatorsRoot) :
    held.importChecked file =
      .error (.wrongChain held.genesisValidatorsRoot file.genesisValidatorsRoot) := by
  simp [Interchange.importChecked, Interchange.sameChain, ensure, other, Functor.map, Except.map]

/-- An import succeeds exactly when the two roots are equal, and then it is the minimal import. -/
theorem importChecked_eq_ok_iff {held file result : Interchange} :
    held.importChecked file = .ok result ↔
      file.genesisValidatorsRoot = held.genesisValidatorsRoot ∧
        result = held.importFile file := by
  unfold Interchange.importChecked
  by_cases same : file.genesisValidatorsRoot = held.genesisValidatorsRoot
  · simp [Interchange.sameChain_iff.mpr same, ensure, same, eq_comm, Functor.map, Except.map]
  · have other : held.sameChain file = false := by simpa [Interchange.sameChain] using same
    simp [other, ensure, same, Functor.map, Except.map]

/-- Checked imports in turn succeed exactly when every file is of the record's chain.

The record they give is then the one that the minimal imports give in turn. -/
theorem foldlM_importChecked_eq_ok_iff {held result : Interchange} {files : List Interchange} :
    files.foldlM Interchange.importChecked held = .ok result ↔
      -- Every file has the genesis validators root of the starting record.
      (∀ file ∈ files, file.genesisValidatorsRoot = held.genesisValidatorsRoot) ∧
        -- The result is that of the imports without the chain test.
        result = files.foldl Interchange.importFile held := by
  induction files generalizing held with
  | nil => simp [pure, Except.pure, eq_comm]
  | cons file rest ih =>
    simp only [List.foldlM_cons, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    cases checked : held.importChecked file with
    | error failure =>
      have other : file.genesisValidatorsRoot ≠ held.genesisValidatorsRoot := fun same => by
        rw [importChecked_eq_ok_iff.mpr ⟨same, rfl⟩] at checked
        cases checked
      simp [bind, Except.bind, other]
    | ok next =>
      obtain ⟨same, rfl⟩ := importChecked_eq_ok_iff.mp checked
      -- An import keeps the genesis validators root of the record.
      have kept : (held.importFile file).genesisValidatorsRoot = held.genesisValidatorsRoot := rfl
      simp only [bind, Except.bind, ih, kept, same, true_and]

/-! ## Signing bounds from the input documents -/

section InputDocuments

open Interchange

/-- Row `i` that names a key gives an entry of that key, with the blocks and votes of the row. -/
private theorem entry_of_ofJson {document row : Json} {decoded : Interchange}
    {rows : Array Json} {i : Nat} {key : BLSPubkey}
    -- The document reads as a record.
    (read : ofJson document = .ok decoded)
    -- Row `i` of its data is the given row.
    (data : field "" "data" document = .ok (.arr rows)) (atRow : rows[i]? = some row)
    -- The key of that row reads as the key.
    (matchesKey : (field "" "pubkey" row >>= readBytes "" 48) = .ok key.bytes) :
    -- The record holds an entry of that key.
    ∃ entry ∈ decoded.data, entry.pubkey = key ∧
      -- Its blocks are the blocks read from this row.
      (field "" "signed_blocks" row >>= readArray (s!".data[{i}]" ++ ".signed_blocks") readBlock) =
        .ok entry.signedBlocks ∧
      -- Its votes are the votes read from the same row.
      (field "" "signed_attestations" row >>=
        readArray (s!".data[{i}]" ++ ".signed_attestations") readAttestation) =
          .ok entry.signedAttestations := by
  -- The indexed row gives its own entry, even when the key occurs again.
  obtain ⟨entry, atEntry, one⟩ := ofJson_data_getElem? read data atRow
  simp only [readEntry, bind_ok_iff] at one
  obtain ⟨_, pub, _, bytes, _, blocks, _, bs, _, votes, _, vs, result⟩ := one
  cases result
  -- The key comparison and the entry reader use the same bytes.
  cases Except.ok.inj (matchesKey.symm.trans (bind_ok_iff.mpr
    ⟨_, field_eq_ok_of_eq_ok pub, readBytes_eq_ok_of_eq_ok bytes⟩))
  exact ⟨_, List.mem_of_getElem? atEntry, rfl,
    bind_ok_iff.mpr ⟨_, field_eq_ok_of_eq_ok blocks, bs⟩,
    bind_ok_iff.mpr ⟨_, field_eq_ok_of_eq_ok votes, vs⟩⟩

/-- After one import, an accepted block is after each block of its key in either input document. -/
theorem lt_slot_of_importFile_ofJson {held file decoded : Interchange}
    {document row block : Json} {rows blocks : Array Json} {i j : Nat} {key : BLSPubkey}
    {slot : Slot} {root : Root}
    -- The document reads as the held record or as the file.
    (read : ofJson document = .ok decoded) (input : decoded = held ∨ decoded = file)
    -- Row `i` of its data is the given row.
    (data : field "" "data" document = .ok (.arr rows)) (atRow : rows[i]? = some row)
    -- The key of that row reads as the key.
    (matchesKey : (field "" "pubkey" row >>= readBytes "" 48) = .ok key.bytes)
    -- The blocks of that row are an array.
    (signed : field "" "signed_blocks" row = .ok (.arr blocks))
    -- Item `j` of that array is the block.
    (atBlock : blocks[j]? = some block)
    -- The record after the import accepts the new block.
    (passed : (held.importFile file).checkBlock key slot root = .ok ()) :
    -- The slot at that position reads successfully.
    ∃ old, (field "" "slot" block >>= readUInt64 "") = .ok old ∧
      -- The new block is strictly later.
      old < slot := by
  obtain ⟨entry, member, same, readBlocks, _⟩ := entry_of_ofJson read data atRow matchesKey
  rw [signed] at readBlocks
  -- Read the block at its position in this entry.
  obtain ⟨old, atOld, one⟩ := readArray_getElem? readBlocks atBlock
  have seen : old ∈ held.blocksOf key ++ file.blocksOf key := by
    have own := mem_blocksOf.mpr ⟨entry, member, same, List.mem_of_getElem? atOld⟩
    rcases input with rfl | rfl
    · exact List.mem_append_left _ own
    · exact List.mem_append_right _ own
  -- Recover the slot from the JSON field, whatever the signing root.
  simp only [readBlock, bind_ok_iff] at one
  obtain ⟨_, found, _, value, _, _, result⟩ := one
  cases result
  exact ⟨_, bind_ok_iff.mpr ⟨_, field_eq_ok_of_eq_ok found, readUInt64_eq_ok_of_eq_ok value⟩,
    lt_slot_of_importFile passed _ seen⟩

/-- After one import, each vote of a key in either input document bounds an accepted vote of it. -/
theorem epochs_of_importFile_ofJson {held file decoded : Interchange}
    {document row vote : Json} {rows votes : Array Json} {i j : Nat} {key : BLSPubkey}
    {source target : Epoch} {root : Root}
    -- The document reads as the held record or as the file.
    (read : ofJson document = .ok decoded) (input : decoded = held ∨ decoded = file)
    -- Row `i` of its data is the given row.
    (data : field "" "data" document = .ok (.arr rows)) (atRow : rows[i]? = some row)
    -- The key of that row reads as the key.
    (matchesKey : (field "" "pubkey" row >>= readBytes "" 48) = .ok key.bytes)
    -- The votes of that row are an array.
    (signed : field "" "signed_attestations" row = .ok (.arr votes))
    -- Item `j` of that array is the vote.
    (atVote : votes[j]? = some vote)
    -- The record after the import accepts the new vote.
    (passed : (held.importFile file).checkAttestation key source target root = .ok ()) :
    -- Both epochs at that position read successfully.
    ∃ s t,
      -- The recorded source epoch.
      (field "" "source_epoch" vote >>= readUInt64 "") = .ok s ∧
      -- The recorded target epoch.
      (field "" "target_epoch" vote >>= readUInt64 "") = .ok t ∧
      -- The new source is at least the recorded source.
      s ≤ source ∧
      -- The new target is after the recorded target.
      t < target := by
  obtain ⟨entry, member, same, _, readVotes⟩ := entry_of_ofJson read data atRow matchesKey
  rw [signed] at readVotes
  -- Both bounds concern the vote at this position, even if different votes set the limits.
  obtain ⟨old, atOld, one⟩ := readArray_getElem? readVotes atVote
  have seen : old ∈ held.attestationsOf key ++ file.attestationsOf key := by
    have own := mem_attestationsOf.mpr ⟨entry, member, same, List.mem_of_getElem? atOld⟩
    rcases input with rfl | rfl
    · exact List.mem_append_left _ own
    · exact List.mem_append_right _ own
  -- Recover both epochs from the fields of the same vote.
  simp only [readAttestation, bind_ok_iff] at one
  obtain ⟨_, src, _, s, _, tgt, _, t, _, _, result⟩ := one
  cases result
  exact ⟨_, _,
    bind_ok_iff.mpr ⟨_, field_eq_ok_of_eq_ok src, readUInt64_eq_ok_of_eq_ok s⟩,
    bind_ok_iff.mpr ⟨_, field_eq_ok_of_eq_ok tgt, readUInt64_eq_ok_of_eq_ok t⟩,
    le_sourceEpoch_of_importFile passed _ seen, lt_targetEpoch_of_importFile passed _ seen⟩

end InputDocuments

/-! ## Imports between signed blocks -/

/-- One step of a signer of blocks: it imports a file, or signs a block header. -/
inductive BlockSignerStep where
  /-- A file is imported with the minimal strategy. -/
  | importFile (file : Interchange)
  /-- A block header is checked against the record, then recorded. -/
  | signBlock (header : BeaconBlockHeader)

/-- A signer of blocks that also imports files, in any order with its blocks.

A function gives the signing root of a header, so the statements below hold for any one. -/
def importAndSignBlocks (signingRootOf : BeaconBlockHeader → Root) (pubkey : BLSPubkey) :
    Interchange → List BlockSignerStep → Except SlashingProtectionError Interchange
  | interchange, [] => .ok interchange
  | interchange, .importFile file :: rest =>
    importAndSignBlocks signingRootOf pubkey (interchange.importFile file) rest
  | interchange, .signBlock header :: rest => do
    interchange.checkBlock pubkey header.slot (signingRootOf header)
    importAndSignBlocks signingRootOf pubkey
      (interchange.recordBlock pubkey header.slot (signingRootOf header)) rest

/-- A slot is at most a limit without a signing root, the least slot of the blocks of a key. -/
private abbrev UnderLimit (interchange : Interchange) (key : BLSPubkey) (slot : Slot) : Prop :=
  ∃ limit, ({ slot := limit, signingRoot := none } : SignedBlockRecord) ∈ interchange.blocksOf key ∧
    slot ≤ limit ∧
    ∀ block ∈ interchange.blocksOf key, limit ≤ block.slot

/-- A block that passes the first two conditions is after a least limit without a root. -/
private theorem lt_slot_of_least_limit {blocks : List SignedBlockRecord} {limit slot : Slot}
    {root : Root} (kept : ({ slot := limit, signingRoot := none } : SignedBlockRecord) ∈ blocks)
    (least : ∀ block ∈ blocks, limit ≤ block.slot)
    (passed : checkBlockSigning blocks slot root = .ok ()) : limit < slot := by
  obtain ⟨free, after⟩ := checkBlockSigning_eq_ok_iff.mp passed
  have minimum : minBlockSlot blocks = some limit := by
    unfold minBlockSlot
    apply List.min?_eq_some_iff.mpr
    refine ⟨List.mem_map.mpr ⟨_, kept, rfl⟩, ?_⟩
    intro value mapped
    obtain ⟨block, member, rfl⟩ := List.mem_map.mp mapped
    exact least block member
  -- The limit has no signing root, so it conflicts with every block at its slot.
  have other : limit ≠ slot := by
    intro same
    simpa [SignedBlockRecord.conflictsWith, same] using free _ kept
  rcases after limit minimum with above | repeated
  · exact above
  · -- A repeat has the slot of a recorded block, which is at least the limit.
    simp only [isRepeatBlock, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at repeated
    obtain ⟨block, member, sameSlot, -⟩ := repeated
    have bound : limit ≤ slot := by
      rw [← sameSlot]
      exact least block member
    exact UInt64.lt_of_le_of_ne bound other

/-- Recording a block that passed its check keeps a slot under a limit. -/
private theorem underLimit_recordBlock {interchange : Interchange} {key : BLSPubkey}
    {old slot : Slot} {root : Root} (under : UnderLimit interchange key old)
    (passed : interchange.checkBlock key slot root = .ok ()) :
    UnderLimit (interchange.recordBlock key slot root) key old := by
  obtain ⟨limit, kept, below, least⟩ := under
  have after := lt_slot_of_least_limit kept least passed
  refine ⟨limit, ?_, below, fun block member => ?_⟩
  · rw [blocksOf_recordBlock]
    exact List.mem_append_left _ kept
  · rw [blocksOf_recordBlock, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact least block member
    · exact UInt64.le_of_lt after

/-- After an import, each block of the two inputs is under a limit. -/
private theorem underLimit_importFile {held file : Interchange} {key : BLSPubkey}
    {old : SignedBlockRecord} (member : old ∈ held.blocksOf key ++ file.blocksOf key) :
    UnderLimit (held.importFile file) key old.slot := by
  rw [← blocksOf_append] at member
  obtain ⟨maximum, limit, bound⟩ := coversSlot_limits member
  have shape := blocksOf_toMinimal limit
  refine ⟨maximum, (shape _).mpr rfl, bound, fun block kept => ?_⟩
  rw [(shape block).mp kept]
  exact UInt64.le_refl _

/-- An import keeps a slot under a limit. -/
private theorem underLimit_importFile_of_underLimit {held file : Interchange}
    {key : BLSPubkey} {old : Slot} (under : UnderLimit held key old) :
    UnderLimit (held.importFile file) key old := by
  obtain ⟨limit, kept, below, -⟩ := under
  obtain ⟨maximum, inside, above, least⟩ :=
    underLimit_importFile (file := file) (List.mem_append_left _ kept)
  exact ⟨maximum, inside, UInt64.le_trans below above, least⟩

/-- A slot under a limit is before each header that the signer signs from then on. -/
private theorem lt_slot_of_underLimit {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List BlockSignerStep}
    {old : Slot} (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    (under : UnderLimit start pubkey old) {header : BeaconBlockHeader}
    (member : .signBlock header ∈ steps) : old < header.slot := by
  induction steps generalizing start with
  | nil => simp at member
  | cons step rest ih =>
    cases step with
    | importFile file =>
      exact ih (start := start.importFile file) signed
        (underLimit_importFile_of_underLimit under) (by simpa using member)
    | signBlock first =>
      obtain ⟨checked, later⟩ := bind_unit_ok_iff.mp signed
      rcases List.mem_cons.mp member with same | inRest
      · cases same
        obtain ⟨limit, kept, below, least⟩ := under
        exact UInt64.lt_of_le_of_lt below (lt_slot_of_least_limit kept least checked)
      · exact ih later (underLimit_recordBlock under checked) inRest

/-- A block of the starting file holds the signing root of each header signed at its slot.

So a block of that file without a signing root leaves its slot unsigned. -/
theorem signingRoot_eq_some_of_importAndSignBlocks {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List BlockSignerStep}
    {old : SignedBlockRecord}
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    (kept : old ∈ start.blocksOf pubkey) {header : BeaconBlockHeader}
    (member : .signBlock header ∈ steps) (sameSlot : old.slot = header.slot) :
    old.signingRoot = some (signingRootOf header) := by
  induction steps generalizing start with
  | nil => simp at member
  | cons step rest ih =>
    cases step with
    | importFile file =>
      -- The import puts the block under a limit, so each later header is after its slot.
      have after := lt_slot_of_underLimit (start := start.importFile file) signed
        (underLimit_importFile (List.mem_append_left _ kept)) (by simpa using member)
      exact absurd sameSlot (UInt64.ne_of_lt after)
    | signBlock first =>
      obtain ⟨checked, later⟩ := bind_unit_ok_iff.mp signed
      rcases List.mem_cons.mp member with same | inRest
      · cases same
        have free := (checkBlockSigning_eq_ok_iff.mp checked).1 old kept
        simpa [SignedBlockRecord.conflictsWith, sameSlot] using free
      · refine ih later ?_ inRest
        rw [blocksOf_recordBlock]
        exact List.mem_append_left _ kept

/-- Two headers of one slot that the signer signed have one signing root.

Files imported between the two do not change this. -/
theorem signingRoot_eq_of_importAndSignBlocks {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List BlockSignerStep}
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    {header1 header2 : BeaconBlockHeader} (member1 : .signBlock header1 ∈ steps)
    (member2 : .signBlock header2 ∈ steps) (sameSlot : header1.slot = header2.slot) :
    signingRootOf header1 = signingRootOf header2 := by
  induction steps generalizing start with
  | nil => simp at member1
  | cons step rest ih =>
    cases step with
    | importFile file =>
      exact ih (start := start.importFile file) signed (by simpa using member1)
        (by simpa using member2)
    | signBlock first =>
      obtain ⟨_, later⟩ := bind_unit_ok_iff.mp signed
      -- A later header of the slot of the first has the root that the first was recorded with.
      have against : ∀ header : BeaconBlockHeader, .signBlock header ∈ rest →
          first.slot = header.slot → signingRootOf first = signingRootOf header := by
        intro header member same
        have recorded := signingRoot_eq_some_of_importAndSignBlocks
          (old := ⟨first.slot, some (signingRootOf first)⟩) later
          (by
            rw [blocksOf_recordBlock]
            exact List.mem_append_right _ (List.mem_singleton_self _))
          member same
        simpa using recorded
      rcases List.mem_cons.mp member1 with head1 | inRest1 <;>
        rcases List.mem_cons.mp member2 with head2 | inRest2
      · cases head1
        cases head2
        rfl
      · cases head1
        exact against header2 inRest2 sameSlot
      · cases head2
        exact (against header1 inRest1 sameSlot.symm).symm
      · exact ih later inRest1 inRest2

/-- If the signer signed both headers of a valid proposer slashing, they differ and share a root.

So the pair is a collision of the signing root. -/
theorem signingRoot_eq_of_importAndSignBlocks_of_processProposerSlashing
    {signingRootOf : BeaconBlockHeader → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List BlockSignerStep}
    -- The signer of the key runs the steps, imports and signatures, from `start` to `finish`.
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    {config : Config} {checks : SignatureChecks} {state after : BeaconState preset fork}
    {slashing : ProposerSlashing}
    -- The proposer slashing is valid in `state`.
    (valid : processProposerSlashing config checks state slashing = .ok after)
    -- The signer signed the first header of the slashing.
    (member1 : .signBlock slashing.signedHeader1.message ∈ steps)
    -- The signer signed the second header of the slashing.
    (member2 : .signBlock slashing.signedHeader2.message ∈ steps) :
    -- The two headers differ.
    slashing.signedHeader1.message ≠ slashing.signedHeader2.message ∧
      -- The two headers have one signing root.
      signingRootOf slashing.signedHeader1.message =
        signingRootOf slashing.signedHeader2.message := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps valid
  exact ⟨run.distinct, signingRoot_eq_of_importAndSignBlocks signed member1 member2 run.sameSlot⟩

/-- If each block of the starting file is after a slot, so is each block that the signer signs.

The starting file holds one or more blocks of the key. -/
theorem lt_slot_of_importAndSignBlocks {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List BlockSignerStep}
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    (nonempty : start.blocksOf pubkey ≠ []) {old : Slot}
    (older : ∀ block ∈ start.blocksOf pubkey, old < block.slot) {header : BeaconBlockHeader}
    (member : .signBlock header ∈ steps) : old < header.slot := by
  induction steps generalizing start with
  | nil => simp at member
  | cons step rest ih =>
    cases step with
    | importFile file =>
      -- The import puts a held block under a limit, so each later header is after its slot.
      obtain ⟨block, kept⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact UInt64.lt_trans (older block kept)
        (lt_slot_of_underLimit (start := start.importFile file) signed
          (underLimit_importFile (List.mem_append_left _ kept)) (by simpa using member))
    | signBlock first =>
      obtain ⟨checked, later⟩ := bind_unit_ok_iff.mp signed
      have after := lt_slot_of_checkBlockSlot nonempty older (bind_unit_ok_iff.mp checked).2
      rcases List.mem_cons.mp member with same | inRest
      · cases same
        exact after
      · -- The block just signed is after the old slot too, so the grown record keeps the bound.
        refine ih later (by simp [blocksOf_recordBlock]) ?_ inRest
        intro block kept
        rw [blocksOf_recordBlock, List.mem_append, List.mem_singleton] at kept
        rcases kept with kept | rfl
        · exact older block kept
        · exact after

/-- No valid proposer slashing pairs a signed header with an older header. -/
theorem processProposerSlashing_ne_ok_of_importAndSignBlocks
    {signingRootOf : BeaconBlockHeader → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List BlockSignerStep}
    -- The signer of the key runs the steps, imports and signatures, from `start` to `finish`.
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    -- The starting file holds one or more blocks of the key.
    (nonempty : start.blocksOf pubkey ≠ []) {old : BeaconBlockHeader}
    -- The older header has its slot before each block of the key in the starting file.
    (older : ∀ block ∈ start.blocksOf pubkey, old.slot < block.slot) {header : BeaconBlockHeader}
    -- The signer signed the header in one of its steps.
    (member : .signBlock header ∈ steps) {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : ProposerSlashing}
    -- The slashing pairs the older header with the signed one, in either order.
    (pair : slashing.signedHeader1.message = old ∧ slashing.signedHeader2.message = header ∨
      slashing.signedHeader1.message = header ∧ slashing.signedHeader2.message = old) :
    -- The proposer slashing fails in every state.
    processProposerSlashing config checks state slashing ≠ .ok after := by
  intro valid
  -- The two headers of a valid proposer slashing have one slot.
  obtain ⟨run, -⟩ := processProposerSlashing_steps valid
  have sameSlot := run.sameSlot
  have before := UInt64.ne_of_lt (lt_slot_of_importAndSignBlocks signed nonempty older member)
  rcases pair with ⟨first, second⟩ | ⟨first, second⟩
  · exact before (by rw [← first, ← second, sameSlot])
  · exact before (by rw [← first, ← second, sameSlot])

/-- A header signed after an import is after each block of the file and of the starting file.

So it meets conditions 1 and 2 of both, whatever the signer recorded or imported in between. -/
theorem lt_slot_of_importAndSignBlocks_of_importFile {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List BlockSignerStep}
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    {file : Interchange} {header : BeaconBlockHeader}
    (order : List.Sublist [.importFile file, .signBlock header] steps) :
    ∀ old ∈ start.blocksOf pubkey ++ file.blocksOf pubkey, old.slot < header.slot := by
  induction steps generalizing start with
  | nil => simp at order
  | cons step rest ih =>
    intro old member
    rcases List.sublist_cons_iff.mp order with inRest | ⟨tail, equal, inTail⟩
    · have later : .signBlock header ∈ rest := inRest.subset (by simp)
      cases step with
      | importFile other =>
        rcases List.mem_append.mp member with held | imported
        · -- An earlier import already puts the blocks of the starting file under a limit.
          exact lt_slot_of_underLimit (start := start.importFile other) signed
            (underLimit_importFile (List.mem_append_left _ held)) later
        · exact ih (start := start.importFile other) signed inRest old
            (List.mem_append_right _ imported)
      | signBlock first =>
        obtain ⟨_, signedRest⟩ := bind_unit_ok_iff.mp signed
        refine ih signedRest inRest old ?_
        rw [blocksOf_recordBlock]
        rcases List.mem_append.mp member with held | imported
        · exact List.mem_append_left _ (List.mem_append_left _ held)
        · exact List.mem_append_right _ imported
    · -- This step imports the file itself, which puts both lists of blocks under a limit.
      cases equal
      exact lt_slot_of_underLimit (start := start.importFile file) signed
        (underLimit_importFile member) (List.singleton_sublist.mp inTail)

/-- Each header that the signer signs meets conditions 1 and 2 of its starting file. -/
theorem checkBlockSigning_of_importAndSignBlocks {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List BlockSignerStep}
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    {header : BeaconBlockHeader} (member : .signBlock header ∈ steps) :
    checkBlockSigning (start.blocksOf pubkey) header.slot (signingRootOf header) = .ok () := by
  refine checkBlockSigning_eq_ok_iff.mpr ⟨fun old kept => ?_, fun minimum computed => ?_⟩
  · by_cases sameSlot : old.slot = header.slot
    · simp [SignedBlockRecord.conflictsWith,
        signingRoot_eq_some_of_importAndSignBlocks signed kept member sameSlot]
    · simp [SignedBlockRecord.conflictsWith, sameSlot]
  · unfold minBlockSlot at computed
    obtain ⟨mapped, least⟩ := List.min?_eq_some_iff.mp computed
    obtain ⟨lowest, kept, rfl⟩ := List.mem_map.mp mapped
    by_cases after : lowest.slot < header.slot
    · exact .inl after
    · -- No signed header is before each block of the file, so this one is at the least slot.
      have notBefore : ¬header.slot < lowest.slot := fun before =>
        UInt64.lt_irrefl _ (lt_slot_of_importAndSignBlocks signed (List.ne_nil_of_mem kept)
          (fun block inFile => UInt64.lt_of_lt_of_le before
            (least _ (List.mem_map.mpr ⟨block, inFile, rfl⟩))) member)
      have sameSlot := UInt64.le_antisymm (UInt64.not_lt.mp notBefore) (UInt64.not_lt.mp after)
      refine .inr (List.any_eq_true.mpr ⟨lowest, kept, ?_⟩)
      simp [sameSlot, signingRoot_eq_some_of_importAndSignBlocks signed kept member sameSlot]

/-- Each header that the signer signs after an import meets conditions 1 and 2 of that file. -/
theorem checkBlockSigning_of_importAndSignBlocks_of_importFile
    {signingRootOf : BeaconBlockHeader → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List BlockSignerStep}
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    {file : Interchange} {header : BeaconBlockHeader}
    (order : List.Sublist [.importFile file, .signBlock header] steps) :
    checkBlockSigning (file.blocksOf pubkey) header.slot (signingRootOf header) = .ok () :=
  checkBlockSigning_of_all_lt fun old kept =>
    lt_slot_of_importAndSignBlocks_of_importFile signed order old (List.mem_append_right _ kept)

/-- Importing a file without entries puts the held record in its minimal form.

So a signer that prunes its record with the minimal strategy imports an empty file. -/
theorem importFile_of_data_eq_nil {held file : Interchange} (empty : file.data = []) :
    held.importFile file = held.toMinimal := by
  simp [Interchange.importFile, empty]

/-! ## A signer of blocks without imports -/

/-- A signer of blocks that imports no file is the signer of blocks without imports. -/
theorem importAndSignBlocks_map_signBlock (signingRootOf : BeaconBlockHeader → Root)
    (pubkey : BLSPubkey) (start : Interchange) (headers : List BeaconBlockHeader) :
    importAndSignBlocks signingRootOf pubkey start (headers.map .signBlock) =
      signBlocks signingRootOf pubkey start headers := by
  induction headers generalizing start with
  | nil => rfl
  | cons first rest ih => simp only [List.map_cons, importAndSignBlocks, signBlocks, ih]

/-- Blocks that a signer signs from a record never share a slot with another signing root.

Two signed block headers of one slot have the same signing root. -/
theorem signingRoot_eq_of_signBlocks {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {headers : List BeaconBlockHeader}
    (signed : signBlocks signingRootOf pubkey start headers = .ok finish)
    {header1 header2 : BeaconBlockHeader} (member1 : header1 ∈ headers)
    (member2 : header2 ∈ headers) (sameSlot : header1.slot = header2.slot) :
    signingRootOf header1 = signingRootOf header2 :=
  signingRoot_eq_of_importAndSignBlocks
    ((importAndSignBlocks_map_signBlock ..).trans signed)
    (List.mem_map_of_mem member1) (List.mem_map_of_mem member2) sameSlot

/-- If such a signer signed both headers of a valid proposer slashing, they differ and share a root.

So the pair is a collision of the signing root. -/
theorem signingRoot_eq_of_processProposerSlashing {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {headers : List BeaconBlockHeader}
    -- The signer of the key signs the headers from the file `start` and ends with `finish`.
    (signed : signBlocks signingRootOf pubkey start headers = .ok finish) {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    {slashing : ProposerSlashing}
    -- The proposer slashing is valid in `state`.
    (valid : processProposerSlashing config checks state slashing = .ok after)
    -- The signer signed the first header of the slashing.
    (member1 : slashing.signedHeader1.message ∈ headers)
    -- The signer signed the second header of the slashing.
    (member2 : slashing.signedHeader2.message ∈ headers) :
    -- The two headers differ.
    slashing.signedHeader1.message ≠ slashing.signedHeader2.message ∧
      -- The two headers have one signing root.
      signingRootOf slashing.signedHeader1.message =
        signingRootOf slashing.signedHeader2.message :=
  signingRoot_eq_of_importAndSignBlocks_of_processProposerSlashing
    ((importAndSignBlocks_map_signBlock ..).trans signed) valid
    (List.mem_map_of_mem member1) (List.mem_map_of_mem member2)

/-- If each block of the starting file is after a slot, so is each block that a signer signs.

The file holds one or more blocks of the key. -/
theorem lt_slot_of_signBlocks {signingRootOf : BeaconBlockHeader → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {headers : List BeaconBlockHeader}
    (signed : signBlocks signingRootOf pubkey start headers = .ok finish)
    (nonempty : start.blocksOf pubkey ≠ []) {old : Slot}
    (older : ∀ block ∈ start.blocksOf pubkey, old < block.slot) {header : BeaconBlockHeader}
    (member : header ∈ headers) : old < header.slot :=
  lt_slot_of_importAndSignBlocks ((importAndSignBlocks_map_signBlock ..).trans signed) nonempty
    older (List.mem_map_of_mem member)

/-- No valid proposer slashing pairs a signed header with a header before each block of the file. -/
theorem processProposerSlashing_ne_ok_of_signBlocks {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {headers : List BeaconBlockHeader}
    -- The signer of the key signs the headers from the file `start` and ends with `finish`.
    (signed : signBlocks signingRootOf pubkey start headers = .ok finish)
    -- The file holds one or more blocks of the key.
    (nonempty : start.blocksOf pubkey ≠ []) {old : BeaconBlockHeader}
    -- The older header has its slot before each block of the key in the file.
    (older : ∀ block ∈ start.blocksOf pubkey, old.slot < block.slot) {header : BeaconBlockHeader}
    -- The signer signed the header.
    (member : header ∈ headers) {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : ProposerSlashing}
    -- The slashing pairs the older header with the signed one, in either order.
    (pair : slashing.signedHeader1.message = old ∧ slashing.signedHeader2.message = header ∨
      slashing.signedHeader1.message = header ∧ slashing.signedHeader2.message = old) :
    -- The proposer slashing fails.
    processProposerSlashing config checks state slashing ≠ .ok after :=
  processProposerSlashing_ne_ok_of_importAndSignBlocks
    ((importAndSignBlocks_map_signBlock ..).trans signed) nonempty older
    (List.mem_map_of_mem member) pair

/-! ## Imports between signed votes -/

/-- One step of a signer of votes: it imports a file, or signs a vote. -/
inductive AttestationSignerStep where
  /-- A file is imported with the minimal strategy. -/
  | importFile (file : Interchange)
  /-- A vote is checked against the record, then recorded. -/
  | signAttestation (data : AttestationData)

/-- A signer of votes that also imports files, in any order with its votes.

A function gives the signing root of a vote, so the statements below hold for any one. -/
def importAndSignAttestations (signingRootOf : AttestationData → Root) (pubkey : BLSPubkey) :
    Interchange → List AttestationSignerStep → Except SlashingProtectionError Interchange
  | interchange, [] => .ok interchange
  | interchange, .importFile file :: rest =>
    importAndSignAttestations signingRootOf pubkey (interchange.importFile file) rest
  | interchange, .signAttestation data :: rest => do
    interchange.checkAttestation pubkey data.source.epoch data.target.epoch (signingRootOf data)
    importAndSignAttestations signingRootOf pubkey
      (interchange.recordAttestation pubkey data.source.epoch data.target.epoch
        (signingRootOf data)) rest

/-- A source and a target are at most those of a limit without a signing root.

The limit has the least source and the least target of the votes of a key. -/
private abbrev UnderEpochLimit (interchange : Interchange) (key : BLSPubkey)
    (source target : Epoch) : Prop :=
  ∃ sourceLimit targetLimit,
    ({ sourceEpoch := sourceLimit
       targetEpoch := targetLimit
       signingRoot := none } : SignedAttestationRecord) ∈ interchange.attestationsOf key ∧
      source ≤ sourceLimit ∧ target ≤ targetLimit ∧
        ∀ vote ∈ interchange.attestationsOf key,
          sourceLimit ≤ vote.sourceEpoch ∧ targetLimit ≤ vote.targetEpoch

/-- A vote that passes the last three conditions is after a least limit without a root.

Its source is at least the source of the limit, and its target is after the target of the limit. -/
private theorem epochs_of_least_limit {votes : List SignedAttestationRecord}
    {sourceLimit targetLimit source target : Epoch} {root : Root}
    (kept :
      { sourceEpoch := sourceLimit, targetEpoch := targetLimit, signingRoot := none } ∈ votes)
    (least : ∀ vote ∈ votes, sourceLimit ≤ vote.sourceEpoch ∧ targetLimit ≤ vote.targetEpoch)
    (passed : checkAttestationSigning votes source target root = .ok ()) :
    sourceLimit ≤ source ∧ targetLimit < target := by
  obtain ⟨free, -, after⟩ := checkAttestationSigning_eq_ok_iff.mp passed
  obtain ⟨-, epochsChecked⟩ := bind_unit_ok_iff.mp passed
  refine ⟨le_sourceEpoch_of_checkSourceEpoch (List.ne_nil_of_mem kept)
    (fun vote member => (least vote member).1) (bind_unit_ok_iff.mp epochsChecked).1, ?_⟩
  -- The limit has no signing root, so it is a double vote with every vote of its target.
  have other : targetLimit ≠ target := by
    intro same
    simpa [SignedAttestationRecord.isSlashableWith, same] using free _ kept
  obtain ⟨lowest, lowestKept, isLeast⟩ :=
    exists_min?_map_eq SignedAttestationRecord.targetEpoch (List.ne_nil_of_mem kept)
  rcases after _ isLeast with above | repeated
  · exact UInt64.lt_of_le_of_lt (least lowest lowestKept).2 above
  · -- A repeat has the target of a recorded vote, which is at least the limit.
    obtain ⟨vote, member, same⟩ := List.any_eq_true.mp repeated
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    have bound : targetLimit ≤ target := same.1.2 ▸ (least vote member).2
    exact UInt64.lt_of_le_of_ne bound other

/-- Recording a vote that passed its check keeps epochs under a limit. -/
private theorem underEpochLimit_recordAttestation {interchange : Interchange}
    {key : BLSPubkey} {oldSource oldTarget source target : Epoch} {root : Root}
    (under : UnderEpochLimit interchange key oldSource oldTarget)
    (passed : interchange.checkAttestation key source target root = .ok ()) :
    UnderEpochLimit (interchange.recordAttestation key source target root) key oldSource
      oldTarget := by
  obtain ⟨sourceLimit, targetLimit, kept, sourceBelow, targetBelow, least⟩ := under
  have after := epochs_of_least_limit kept least passed
  refine ⟨sourceLimit, targetLimit, ?_, sourceBelow, targetBelow, fun vote member => ?_⟩
  · rw [attestationsOf_recordAttestation]
    exact List.mem_append_left _ kept
  · rw [attestationsOf_recordAttestation, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact least vote member
    · exact ⟨after.1, UInt64.le_of_lt after.2⟩

/-- After an import, the epochs of each vote of the two inputs are under a limit. -/
private theorem underEpochLimit_importFile {held file : Interchange} {key : BLSPubkey}
    {old : SignedAttestationRecord}
    (member : old ∈ held.attestationsOf key ++ file.attestationsOf key) :
    UnderEpochLimit (held.importFile file) key old.sourceEpoch old.targetEpoch := by
  rw [← attestationsOf_append] at member
  obtain ⟨maxSource, maxTarget, limits, sourceBound, targetBound⟩ := coversEpochs_limits member
  have shape := attestationsOf_toMinimal limits
  refine ⟨maxSource, maxTarget, (shape _).mpr rfl, sourceBound, targetBound,
    fun vote kept => ?_⟩
  rw [(shape vote).mp kept]
  exact ⟨UInt64.le_refl _, UInt64.le_refl _⟩

/-- An import keeps epochs under a limit. -/
private theorem underEpochLimit_importFile_of_underEpochLimit {held file : Interchange}
    {key : BLSPubkey} {source target : Epoch} (under : UnderEpochLimit held key source target) :
    UnderEpochLimit (held.importFile file) key source target := by
  obtain ⟨sourceLimit, targetLimit, kept, sourceBelow, targetBelow, -⟩ := under
  obtain ⟨maxSource, maxTarget, inside, sourceAbove, targetAbove, least⟩ :=
    underEpochLimit_importFile (file := file) (List.mem_append_left _ kept)
  exact ⟨maxSource, maxTarget, inside, UInt64.le_trans sourceBelow sourceAbove,
    UInt64.le_trans targetBelow targetAbove, least⟩

/-- Epochs under a limit are before each vote that the signer signs from then on.

Each such vote has a source at least the first epoch, and a target after the second. -/
private theorem epochs_of_underEpochLimit {signingRootOf : AttestationData → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List AttestationSignerStep}
    {source target : Epoch}
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    (under : UnderEpochLimit start pubkey source target) {data : AttestationData}
    (member : .signAttestation data ∈ steps) :
    source ≤ data.source.epoch ∧ target < data.target.epoch := by
  induction steps generalizing start with
  | nil => simp at member
  | cons step rest ih =>
    cases step with
    | importFile file =>
      exact ih (start := start.importFile file) signed
        (underEpochLimit_importFile_of_underEpochLimit under) (by simpa using member)
    | signAttestation first =>
      obtain ⟨checked, later⟩ := bind_unit_ok_iff.mp signed
      rcases List.mem_cons.mp member with same | inRest
      · cases same
        obtain ⟨sourceLimit, targetLimit, kept, sourceBelow, targetBelow, least⟩ := under
        have after := epochs_of_least_limit kept least checked
        exact ⟨UInt64.le_trans sourceBelow after.1, UInt64.lt_of_le_of_lt targetBelow after.2⟩
      · exact ih later (underEpochLimit_recordAttestation under checked) inRest

/-- One more element keeps the least value of a field, when its field is at least that value. -/
private theorem min?_map_append_singleton {α : Type} {xs : List α} {x : α}
    (field : α → UInt64) {least : UInt64} (computed : (xs.map field).min? = some least)
    (above : least ≤ field x) : ((xs ++ [x]).map field).min? = some least := by
  obtain ⟨member, bound⟩ := List.min?_eq_some_iff.mp computed
  refine List.min?_eq_some_iff.mpr ⟨?_, fun value mapped => ?_⟩
  · rw [List.map_append]
    exact List.mem_append_left _ member
  · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at mapped
    rcases mapped with mapped | rfl
    · exact bound value mapped
    · exact above

/-- A vote that passes conditions 3, 4 and 5 after an accepted vote also passes them without it.

The accepted vote passed them against the same votes. -/
private theorem checkAttestationSigning_of_append {votes : List SignedAttestationRecord}
    {firstSource firstTarget source target : Epoch} {firstRoot root : Root}
    -- The first vote passes the checks against `votes`.
    (accepted : checkAttestationSigning votes firstSource firstTarget firstRoot = .ok ())
    -- The new vote passes them against `votes` followed by the record of the first vote.
    (passed :
      checkAttestationSigning
          (votes ++
            [{ sourceEpoch := firstSource
               targetEpoch := firstTarget
               signingRoot := some firstRoot }])
          source target root =
        .ok ()) :
    -- The new vote passes them against `votes` alone.
    checkAttestationSigning votes source target root = .ok () := by
  obtain ⟨-, firstAbove, firstAfter⟩ := checkAttestationSigning_eq_ok_iff.mp accepted
  obtain ⟨free, above, after⟩ := checkAttestationSigning_eq_ok_iff.mp passed
  refine checkAttestationSigning_eq_ok_iff.mpr
    ⟨fun vote member => free vote (List.mem_append_left _ member), fun minimum computed => ?_,
      fun minimum computed => ?_⟩
  · exact above minimum (min?_map_append_singleton SignedAttestationRecord.sourceEpoch computed
      (firstAbove minimum computed))
  · -- The accepted vote has a target at least the least one, so the least target stays.
    have bound : minimum ≤ firstTarget := by
      rcases firstAfter minimum computed with below | repeated
      · exact UInt64.le_of_lt below
      · obtain ⟨vote, member, same⟩ := List.any_eq_true.mp repeated
        simp only [Bool.and_eq_true, beq_iff_eq] at same
        unfold minTargetEpoch at computed
        exact same.1.2 ▸ (List.min?_eq_some_iff.mp computed).2 _
          (List.mem_map.mpr ⟨vote, member, rfl⟩)
    rcases after minimum (min?_map_append_singleton SignedAttestationRecord.targetEpoch computed
      bound) with below | repeated
    · exact .inl below
    · rw [isRepeatAttestation, List.any_append, Bool.or_eq_true] at repeated
      rcases repeated with repeated | repeated
      · exact .inr repeated
      · -- A repeat of the record has the epochs and the root of the accepted vote.
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq,
          Option.some.injEq] at repeated
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := repeated
        exact firstAfter minimum computed

/-- Each vote that the signer signs meets conditions 3, 4 and 5 of its starting file. -/
theorem checkAttestationSigning_of_importAndSignAttestations
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List AttestationSignerStep}
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    {data : AttestationData} (member : .signAttestation data ∈ steps) :
    checkAttestationSigning (start.attestationsOf pubkey) data.source.epoch data.target.epoch
      (signingRootOf data) = .ok () := by
  induction steps generalizing start with
  | nil => simp at member
  | cons step rest ih =>
    cases step with
    | importFile file =>
      -- The import puts each vote of the starting file under a limit, so the vote is after it.
      have after : ∀ old ∈ start.attestationsOf pubkey,
          old.sourceEpoch ≤ data.source.epoch ∧ old.targetEpoch < data.target.epoch :=
        fun old kept => epochs_of_underEpochLimit (start := start.importFile file) signed
          (underEpochLimit_importFile (List.mem_append_left _ kept)) (by simpa using member)
      exact checkAttestationSigning_of_all_le_of_all_lt (fun old kept => (after old kept).1)
        (fun old kept => (after old kept).2)
    | signAttestation first =>
      obtain ⟨checked, later⟩ := bind_unit_ok_iff.mp signed
      rcases List.mem_cons.mp member with same | inRest
      · cases same
        exact checked
      · have passed := ih later inRest
        rw [attestationsOf_recordAttestation] at passed
        exact checkAttestationSigning_of_append checked passed

/-- Each vote that the signer signs is not slashable with a vote of its starting file. -/
theorem isSlashableWith_eq_false_of_importAndSignAttestations
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List AttestationSignerStep}
    -- The signer of the key runs the steps, imports and signatures, from `start` to `finish`.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    -- The record is a vote of the key in the starting file.
    {attestation : SignedAttestationRecord} (imported : attestation ∈ start.attestationsOf pubkey)
    -- The signer signed the vote `data` in one of its steps.
    {data : AttestationData} (member : .signAttestation data ∈ steps) :
    -- The record is not slashable with the vote, by epochs and, for a double vote, signing root.
    attestation.isSlashableWith data.source.epoch data.target.epoch (signingRootOf data) =
      false :=
  (checkAttestationSigning_eq_ok_iff.mp
    (checkAttestationSigning_of_importAndSignAttestations signed member)).1 _ imported

/-- Two votes that the signer signed and that Casper FFG forbids together have one signing root.

Files imported between the two do not change this. -/
theorem signingRoot_eq_of_importAndSignAttestations {signingRootOf : AttestationData → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List AttestationSignerStep}
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    {data1 data2 : AttestationData} (member1 : .signAttestation data1 ∈ steps)
    (member2 : .signAttestation data2 ∈ steps)
    (slashable : isSlashableAttestationData data1 data2 = true) :
    signingRootOf data1 = signingRootOf data2 := by
  induction steps generalizing start with
  | nil => simp at member1
  | cons step rest ih =>
    cases step with
    | importFile file =>
      exact ih (start := start.importFile file) signed (by simpa using member1)
        (by simpa using member2)
    | signAttestation first =>
      obtain ⟨_, later⟩ := bind_unit_ok_iff.mp signed
      -- A later vote is not slashable with the record of the first, as the record sees it.
      have against : ∀ data : AttestationData, .signAttestation data ∈ rest →
          (⟨first.source.epoch, first.target.epoch, some (signingRootOf first)⟩ :
            SignedAttestationRecord).isSlashableWith data.source.epoch data.target.epoch
              (signingRootOf data) = false := by
        intro data member
        refine isSlashableWith_eq_false_of_importAndSignAttestations later ?_ member
        rw [attestationsOf_recordAttestation]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      rcases List.mem_cons.mp member1 with head1 | inRest1 <;>
        rcases List.mem_cons.mp member2 with head2 | inRest2
      · cases head1
        cases head2
        rfl
      · cases head1
        exact signingRoot_eq_of_isSlashableWith_eq_false (against data2 inRest2) (.inl slashable)
      · cases head2
        exact (signingRoot_eq_of_isSlashableWith_eq_false (against data1 inRest1)
          (.inr slashable)).symm
      · exact ih later inRest1 inRest2

/-- If each vote of the starting file has a source at least an epoch, so does each signed vote.

The starting file holds one or more votes of the key. -/
theorem le_sourceEpoch_of_importAndSignAttestations {signingRootOf : AttestationData → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List AttestationSignerStep}
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    (nonempty : start.attestationsOf pubkey ≠ []) {old : Epoch}
    (older : ∀ attestation ∈ start.attestationsOf pubkey, old ≤ attestation.sourceEpoch)
    {data : AttestationData} (member : .signAttestation data ∈ steps) :
    old ≤ data.source.epoch := by
  obtain ⟨-, epochsChecked⟩ :=
    bind_unit_ok_iff.mp (checkAttestationSigning_of_importAndSignAttestations signed member)
  exact le_sourceEpoch_of_checkSourceEpoch nonempty older (bind_unit_ok_iff.mp epochsChecked).1

/-- If each vote of the starting file has a target after an epoch, so does each signed vote.

The starting file holds one or more votes of the key. -/
theorem lt_targetEpoch_of_importAndSignAttestations {signingRootOf : AttestationData → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List AttestationSignerStep}
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    (nonempty : start.attestationsOf pubkey ≠ []) {old : Epoch}
    (older : ∀ attestation ∈ start.attestationsOf pubkey, old < attestation.targetEpoch)
    {data : AttestationData} (member : .signAttestation data ∈ steps) :
    old < data.target.epoch := by
  obtain ⟨-, epochsChecked⟩ :=
    bind_unit_ok_iff.mp (checkAttestationSigning_of_importAndSignAttestations signed member)
  exact lt_targetEpoch_of_checkTargetEpoch nonempty older (bind_unit_ok_iff.mp epochsChecked).2

/-- No vote that the signer signs is slashable with an older vote, in either order. -/
theorem isSlashableAttestationData_eq_false_of_importAndSignAttestations
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List AttestationSignerStep}
    -- The signer of the key runs the steps, imports and signatures, from `start` to `finish`.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    -- The starting file holds one or more votes of the key.
    (nonempty : start.attestationsOf pubkey ≠ []) {old : AttestationData}
    -- The older vote has a source at most, and a target before, those of each vote of the file.
    (older : ∀ attestation ∈ start.attestationsOf pubkey,
      old.source.epoch ≤ attestation.sourceEpoch ∧ old.target.epoch < attestation.targetEpoch)
    -- The signer signed the vote `data` in one of its steps.
    {data : AttestationData} (member : .signAttestation data ∈ steps) :
    -- The two votes are slashable in neither order.
    isSlashableAttestationData old data = false ∧ isSlashableAttestationData data old = false :=
  isSlashableAttestationData_eq_false_of_le_of_lt
    (le_sourceEpoch_of_importAndSignAttestations signed nonempty
      (fun attestation kept => (older attestation kept).1) member)
    (lt_targetEpoch_of_importAndSignAttestations signed nonempty
      (fun attestation kept => (older attestation kept).2) member)

/-- A vote signed after an import is after each vote of the file and of the starting file. -/
private theorem epochs_of_importAndSignAttestations_of_importFile
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List AttestationSignerStep}
    -- The signer of the key runs the steps, imports and signatures, from `start` to `finish`.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    {file : Interchange} {data : AttestationData}
    -- The steps import the file before they sign the vote.
    (order : List.Sublist [.importFile file, .signAttestation data] steps) :
    -- Each vote of the key in the starting file or the imported file is earlier.
    ∀ old ∈ start.attestationsOf pubkey ++ file.attestationsOf pubkey,
      -- Its source is at most that of the vote, and its target is before that of the vote.
      old.sourceEpoch ≤ data.source.epoch ∧ old.targetEpoch < data.target.epoch := by
  induction steps generalizing start with
  | nil => simp at order
  | cons step rest ih =>
    intro old member
    rcases List.sublist_cons_iff.mp order with inRest | ⟨tail, equal, inTail⟩
    · have later : .signAttestation data ∈ rest := inRest.subset (by simp)
      cases step with
      | importFile other =>
        rcases List.mem_append.mp member with held | imported
        · -- An earlier import already puts the votes of the starting file under a limit.
          exact epochs_of_underEpochLimit (start := start.importFile other) signed
            (underEpochLimit_importFile (List.mem_append_left _ held)) later
        · exact ih (start := start.importFile other) signed inRest old
            (List.mem_append_right _ imported)
      | signAttestation first =>
        obtain ⟨_, signedRest⟩ := bind_unit_ok_iff.mp signed
        refine ih signedRest inRest old ?_
        rw [attestationsOf_recordAttestation]
        rcases List.mem_append.mp member with held | imported
        · exact List.mem_append_left _ (List.mem_append_left _ held)
        · exact List.mem_append_right _ imported
    · -- This step imports the file itself, which puts both lists of votes under a limit.
      cases equal
      exact epochs_of_underEpochLimit (start := start.importFile file) signed
        (underEpochLimit_importFile member) (List.singleton_sublist.mp inTail)

/-- A vote signed after an import has a source at least that of each vote of the imported file. -/
theorem le_sourceEpoch_of_importAndSignAttestations_of_importFile
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List AttestationSignerStep}
    -- The signer of the key runs the steps, imports and signatures, from `start` to `finish`.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    {file : Interchange} {data : AttestationData}
    -- The steps import the file before they sign the vote.
    (order : List.Sublist [.importFile file, .signAttestation data] steps) :
    -- Each vote of the key in the two files has a source at most that of the vote.
    ∀ old ∈ start.attestationsOf pubkey ++ file.attestationsOf pubkey,
      old.sourceEpoch ≤ data.source.epoch :=
  fun old member => (epochs_of_importAndSignAttestations_of_importFile signed order old member).1

/-- A vote signed after an import has a target after that of each vote of the imported file. -/
theorem lt_targetEpoch_of_importAndSignAttestations_of_importFile
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List AttestationSignerStep}
    -- The signer of the key runs the steps, imports and signatures, from `start` to `finish`.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    {file : Interchange} {data : AttestationData}
    -- The steps import the file before they sign the vote.
    (order : List.Sublist [.importFile file, .signAttestation data] steps) :
    -- Each vote of the key in the starting file or the imported file has an earlier target.
    ∀ old ∈ start.attestationsOf pubkey ++ file.attestationsOf pubkey,
      old.targetEpoch < data.target.epoch :=
  fun old member => (epochs_of_importAndSignAttestations_of_importFile signed order old member).2

/-- Each vote that the signer signs after an import meets conditions 3, 4 and 5 of that file. -/
theorem checkAttestationSigning_of_importAndSignAttestations_of_importFile
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey}
    {start finish : Interchange} {steps : List AttestationSignerStep}
    -- The signer of the key runs the steps, imports and signatures, from `start` to `finish`.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    {file : Interchange} {data : AttestationData}
    -- The steps import the file before they sign the vote.
    (order : List.Sublist [.importFile file, .signAttestation data] steps) :
    -- The signing check of the vote against the votes of the key in the file passes.
    checkAttestationSigning (file.attestationsOf pubkey) data.source.epoch data.target.epoch
      (signingRootOf data) = .ok () :=
  checkAttestationSigning_of_all_le_of_all_lt
    (fun old kept => le_sourceEpoch_of_importAndSignAttestations_of_importFile signed order old
      (List.mem_append_right _ kept))
    (fun old kept => lt_targetEpoch_of_importAndSignAttestations_of_importFile signed order old
      (List.mem_append_right _ kept))

/-! ## A signer of votes without imports -/

/-- A signer of votes that imports no file is the signer of votes without imports. -/
theorem importAndSignAttestations_map_signAttestation (signingRootOf : AttestationData → Root)
    (pubkey : BLSPubkey) (start : Interchange) (votes : List AttestationData) :
    importAndSignAttestations signingRootOf pubkey start (votes.map .signAttestation) =
      signAttestations signingRootOf pubkey start votes := by
  induction votes generalizing start with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, importAndSignAttestations, signAttestations, ih]

/-- Two signed votes that Casper FFG forbids together have the same signing root.

So such a pair is a collision of the signing root, since the two votes are different. -/
theorem signingRoot_eq_of_signAttestations {signingRootOf : AttestationData → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {votes : List AttestationData}
    (signed : signAttestations signingRootOf pubkey start votes = .ok finish)
    {data1 data2 : AttestationData} (member1 : data1 ∈ votes) (member2 : data2 ∈ votes)
    (slashable : isSlashableAttestationData data1 data2 = true) :
    signingRootOf data1 = signingRootOf data2 :=
  signingRoot_eq_of_importAndSignAttestations
    ((importAndSignAttestations_map_signAttestation ..).trans signed)
    (List.mem_map_of_mem member1) (List.mem_map_of_mem member2) slashable

/-- Each vote that a signer signs is not slashable with a vote of the file it started from.

The comparison is the one the record allows: by epochs, and by signing root for a double vote. -/
theorem isSlashableWith_eq_false_of_signAttestations {signingRootOf : AttestationData → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {votes : List AttestationData}
    (signed : signAttestations signingRootOf pubkey start votes = .ok finish)
    {attestation : SignedAttestationRecord} (imported : attestation ∈ start.attestationsOf pubkey)
    {data : AttestationData} (member : data ∈ votes) :
    attestation.isSlashableWith data.source.epoch data.target.epoch (signingRootOf data) =
      false :=
  isSlashableWith_eq_false_of_importAndSignAttestations
    ((importAndSignAttestations_map_signAttestation ..).trans signed) imported
    (List.mem_map_of_mem member)

/-- No vote that a signer signs is slashable with a vote older than each vote of its file. -/
theorem isSlashableAttestationData_eq_false_of_signAttestations
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey} {start finish : Interchange}
    {votes : List AttestationData}
    -- The signer of the key signs the votes from the file `start` and ends with `finish`.
    (signed : signAttestations signingRootOf pubkey start votes = .ok finish)
    -- The file holds one or more votes of the key.
    (nonempty : start.attestationsOf pubkey ≠ []) {old : AttestationData}
    -- The older vote has a source at most, and a target before, those of each vote of the file.
    (older : ∀ attestation ∈ start.attestationsOf pubkey,
      old.source.epoch ≤ attestation.sourceEpoch ∧ old.target.epoch < attestation.targetEpoch)
    -- The signer signed the vote `data`.
    {data : AttestationData} (member : data ∈ votes) :
    -- The two votes are slashable in neither order.
    isSlashableAttestationData old data = false ∧ isSlashableAttestationData data old = false :=
  isSlashableAttestationData_eq_false_of_importAndSignAttestations
    ((importAndSignAttestations_map_signAttestation ..).trans signed) nonempty older
    (List.mem_map_of_mem member)

end EthLib.Consensus
