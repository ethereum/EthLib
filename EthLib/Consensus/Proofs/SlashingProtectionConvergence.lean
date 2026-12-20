module

public import EthLib.Consensus.Proofs.SlashingProtectionLimits

/-!
# Proofs: slashing protection imports converge and compact records are canonical

Any nonempty sequence of [minimal imports][minimal] equals one compaction of all the entries.

The order, batching and repeats of the files, and which entries were held first, do not matter.

This rests on the strict reading here: all signing roots go, and the maxima are taken one by one.

Two compact records are equal exactly when they share a chain, keys and every signing answer.

[minimal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3076.md#advice-for-minimal-databases
-/

@[expose] public section

namespace EthLib.Consensus.Interchange

open EthLib EthLib.Base EthLib.Consensus EthLib.Cryptography.Bls

/-- Each key of one list is named in another, and each of its messages is at or below one there. -/
private structure CoversMessages (left right : List InterchangeEntry) : Prop where
  named : ∀ entry ∈ left, ∃ other ∈ right, other.pubkey = entry.pubkey
  slot : ∀ key slot, HoldsBlockSlot left key slot →
    ∃ other, HoldsBlockSlot right key other ∧ slot ≤ other
  source : ∀ key epoch, HoldsSourceEpoch left key epoch →
    ∃ other, HoldsSourceEpoch right key other ∧ epoch ≤ other
  target : ∀ key epoch, HoldsTargetEpoch left key epoch →
    ∃ other, HoldsTargetEpoch right key other ∧ epoch ≤ other

/-- The exact limits of two lists that cover each other agree. -/
private theorem ExactLimits.unique {left right : List InterchangeEntry} {key : BLSPubkey}
    {found1 found2 : Option (Option Slot × Option (Epoch × Epoch))}
    (exact1 : ExactLimits left key found1) (exact2 : ExactLimits right key found2)
    (there : CoversMessages left right) (back : CoversMessages right left) : found1 = found2 := by
  cases found1 with
  | none =>
    cases found2 with
    | none => rfl
    | some value =>
      obtain ⟨entry, member, named⟩ := exact2.present value rfl
      obtain ⟨other, member, same⟩ := back.named entry member
      exact absurd (same.trans named) (exact1.absent rfl other member)
  | some value1 =>
    cases found2 with
    | none =>
      obtain ⟨entry, member, named⟩ := exact1.present value1 rfl
      obtain ⟨other, member, same⟩ := there.named entry member
      exact absurd (same.trans named) (exact2.absent rfl other member)
    | some value2 =>
      obtain ⟨slots1, epochs1⟩ := value1
      obtain ⟨slots2, epochs2⟩ := value2
      have slots : slots1 = slots2 := by
        cases slots1 with
        | none =>
          cases slots2 with
          | none => rfl
          | some limit =>
            obtain ⟨other, seen, -⟩ := back.slot key limit (exact2.slot _ _ rfl).1
            exact absurd seen (exact1.noSlot _ rfl other)
        | some limit1 =>
          cases slots2 with
          | none =>
            obtain ⟨other, seen, -⟩ := there.slot key limit1 (exact1.slot _ _ rfl).1
            exact absurd seen (exact2.noSlot _ rfl other)
          | some limit2 =>
            obtain ⟨seen1, above1⟩ := exact1.slot _ _ rfl
            obtain ⟨seen2, above2⟩ := exact2.slot _ _ rfl
            obtain ⟨o1, at1, le1⟩ := there.slot key limit1 seen1
            obtain ⟨o2, at2, le2⟩ := back.slot key limit2 seen2
            exact congrArg some (UInt64.le_antisymm (UInt64.le_trans le1 (above2 o1 at1))
              (UInt64.le_trans le2 (above1 o2 at2)))
      have epochs : epochs1 = epochs2 := by
        cases epochs1 with
        | none =>
          cases epochs2 with
          | none => rfl
          | some limit =>
            obtain ⟨other, seen, -⟩ := back.source key limit.1 (exact2.epochs _ _ _ rfl).1.1
            exact absurd seen ((exact1.noEpochs _ rfl).1 other)
        | some limit1 =>
          cases epochs2 with
          | none =>
            obtain ⟨other, seen, -⟩ := there.source key limit1.1 (exact1.epochs _ _ _ rfl).1.1
            exact absurd seen ((exact2.noEpochs _ rfl).1 other)
          | some limit2 =>
            obtain ⟨source1, target1⟩ := limit1
            obtain ⟨source2, target2⟩ := limit2
            obtain ⟨⟨s1, aboveS1⟩, t1, aboveT1⟩ := exact1.epochs _ _ _ rfl
            obtain ⟨⟨s2, aboveS2⟩, t2, aboveT2⟩ := exact2.epochs _ _ _ rfl
            obtain ⟨a1, at1, le1⟩ := there.source key source1 s1
            obtain ⟨a2, at2, le2⟩ := back.source key source2 s2
            obtain ⟨b1, bt1, me1⟩ := there.target key target1 t1
            obtain ⟨b2, bt2, me2⟩ := back.target key target2 t2
            rw [UInt64.le_antisymm (UInt64.le_trans le1 (aboveS2 a1 at1))
                (UInt64.le_trans le2 (aboveS1 a2 at2)),
              UInt64.le_antisymm (UInt64.le_trans me1 (aboveT2 b1 bt1))
                (UInt64.le_trans me2 (aboveT1 b2 bt2))]
      rw [slots, epochs]

/-- Records with the same limits for every key have the same compact form. -/
private theorem toMinimal_congr {left right : Interchange}
    (root : left.genesisValidatorsRoot = right.genesisValidatorsRoot)
    (same : ∀ key : BLSPubkey, left.limits[key]? = right.limits[key]?) :
    left.toMinimal = right.toMinimal := by
  have lists : left.limits.toList = right.limits.toList :=
    Std.TreeMap.equiv_iff_toList_eq.mp (Std.TreeMap.Equiv.of_forall_constGet?_eq same)
  unfold Interchange.toMinimal
  rw [lists, root]

/-- Records of one chain that cover each other have one compact form. -/
private theorem toMinimal_of_coversMessages {left right : Interchange}
    (root : left.genesisValidatorsRoot = right.genesisValidatorsRoot)
    (there : CoversMessages left.data right.data) (back : CoversMessages right.data left.data) :
    left.toMinimal = right.toMinimal :=
  toMinimal_congr root fun key =>
    (exactLimits_limits left key).unique (exactLimits_limits right key) there back

/-- The compact form of a record covers it, and is covered by it. -/
private theorem coversMessages_toMinimal (record : Interchange) :
    CoversMessages record.toMinimal.data record.data ∧
      CoversMessages record.data record.toMinimal.data := by
  have exact := exactLimits_limits record
  -- The entry of a named key in the compact record.
  have held : ∀ key : BLSPubkey, (∃ entry ∈ record.data, entry.pubkey = key) →
      ∃ slots epochs, record.limits[key]? = some (slots, epochs) ∧
        ({ pubkey := key
           signedBlocks := slots.toList.map (fun slot => { slot := slot, signingRoot := none })
           signedAttestations := epochs.toList.map (fun pair =>
             { sourceEpoch := pair.1, targetEpoch := pair.2, signingRoot := none }) } :
          InterchangeEntry) ∈
            record.toMinimal.data := by
    rintro key ⟨entry, member, named⟩
    cases found : record.limits[key]? with
    | none => exact absurd named ((exact key).absent found entry member)
    | some value => exact ⟨value.1, value.2, rfl, mem_toMinimal.mpr ⟨_, _, found, rfl, rfl⟩⟩
  constructor
  · constructor
    · intro entry member
      obtain ⟨slots, epochs, found, -, -⟩ := mem_toMinimal.mp member
      exact (exact _).present _ found
    · rintro key slot ⟨entry, member, rfl, block, signed, rfl⟩
      obtain ⟨slots, epochs, found, blocks, -⟩ := mem_toMinimal.mp member
      rw [blocks] at signed
      cases slots with
      | none => simp at signed
      | some limit =>
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at signed
        subst signed
        exact ⟨limit, ((exact _).slot _ _ found).1, UInt64.le_refl _⟩
    · rintro key epoch ⟨entry, member, rfl, vote, signed, rfl⟩
      obtain ⟨slots, epochs, found, -, votes⟩ := mem_toMinimal.mp member
      rw [votes] at signed
      cases epochs with
      | none => simp at signed
      | some limit =>
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at signed
        subst signed
        exact ⟨limit.1, ((exact _).epochs _ _ _ found).1.1, UInt64.le_refl _⟩
    · rintro key epoch ⟨entry, member, rfl, vote, signed, rfl⟩
      obtain ⟨slots, epochs, found, -, votes⟩ := mem_toMinimal.mp member
      rw [votes] at signed
      cases epochs with
      | none => simp at signed
      | some limit =>
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at signed
        subst signed
        exact ⟨limit.2, ((exact _).epochs _ _ _ found).2.1, UInt64.le_refl _⟩
  · constructor
    · intro entry member
      obtain ⟨_, _, -, kept⟩ := held entry.pubkey ⟨entry, member, rfl⟩
      exact ⟨_, kept, rfl⟩
    · intro key slot seen
      obtain ⟨entry, member, named, -⟩ := id seen
      obtain ⟨slots, epochs, found, kept⟩ := held key ⟨entry, member, named⟩
      cases slots with
      | none => exact absurd seen ((exact key).noSlot _ found slot)
      | some limit =>
        exact ⟨limit, ⟨_, kept, rfl, _, List.mem_singleton.mpr rfl, rfl⟩,
          ((exact key).slot _ _ found).2 slot seen⟩
    · intro key epoch seen
      obtain ⟨entry, member, named, -⟩ := id seen
      obtain ⟨slots, epochs, found, kept⟩ := held key ⟨entry, member, named⟩
      cases epochs with
      | none => exact absurd seen (((exact key).noEpochs _ found).1 epoch)
      | some limit =>
        exact ⟨limit.1, ⟨_, kept, rfl, _, List.mem_singleton.mpr rfl, rfl⟩,
          ((exact key).epochs _ _ _ found).1.2 epoch seen⟩
    · intro key epoch seen
      obtain ⟨entry, member, named, -⟩ := id seen
      obtain ⟨slots, epochs, found, kept⟩ := held key ⟨entry, member, named⟩
      cases epochs with
      | none => exact absurd seen (((exact key).noEpochs _ found).2 epoch)
      | some limit =>
        exact ⟨limit.2, ⟨_, kept, rfl, _, List.mem_singleton.mpr rfl, rfl⟩,
          ((exact key).epochs _ _ _ found).2.2 epoch seen⟩

/-- More entries on both sides keep one list covered by another. -/
private theorem CoversMessages.append {left right : List InterchangeEntry}
    (covers : CoversMessages left right) (more : List InterchangeEntry) :
    CoversMessages (left ++ more) (right ++ more) := by
  constructor
  · intro entry member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨other, member, same⟩ := covers.named entry member
      exact ⟨other, List.mem_append_left _ member, same⟩
    · exact ⟨entry, List.mem_append_right _ member, rfl⟩
  · rintro key slot ⟨entry, member, held⟩
    rcases List.mem_append.mp member with member | member
    · obtain ⟨other, ⟨e, m, h⟩, le⟩ := covers.slot key slot ⟨entry, member, held⟩
      exact ⟨other, ⟨e, List.mem_append_left _ m, h⟩, le⟩
    · exact ⟨slot, ⟨entry, List.mem_append_right _ member, held⟩, UInt64.le_refl _⟩
  · rintro key slot ⟨entry, member, held⟩
    rcases List.mem_append.mp member with member | member
    · obtain ⟨other, ⟨e, m, h⟩, le⟩ := covers.source key slot ⟨entry, member, held⟩
      exact ⟨other, ⟨e, List.mem_append_left _ m, h⟩, le⟩
    · exact ⟨slot, ⟨entry, List.mem_append_right _ member, held⟩, UInt64.le_refl _⟩
  · rintro key slot ⟨entry, member, held⟩
    rcases List.mem_append.mp member with member | member
    · obtain ⟨other, ⟨e, m, h⟩, le⟩ := covers.target key slot ⟨entry, member, held⟩
      exact ⟨other, ⟨e, List.mem_append_left _ m, h⟩, le⟩
    · exact ⟨slot, ⟨entry, List.mem_append_right _ member, held⟩, UInt64.le_refl _⟩

/-- A list whose entries are all in another is covered by it. -/
private theorem CoversMessages.of_subset {left right : List InterchangeEntry}
    (inside : ∀ entry ∈ left, entry ∈ right) : CoversMessages left right :=
  ⟨fun entry member => ⟨entry, inside entry member, rfl⟩,
    fun _ slot ⟨entry, member, held⟩ =>
      ⟨slot, ⟨entry, inside entry member, held⟩, UInt64.le_refl _⟩,
    fun _ epoch ⟨entry, member, held⟩ =>
      ⟨epoch, ⟨entry, inside entry member, held⟩, UInt64.le_refl _⟩,
    fun _ epoch ⟨entry, member, held⟩ =>
      ⟨epoch, ⟨entry, inside entry member, held⟩, UInt64.le_refl _⟩⟩

/-- Compacting before more entries arrive changes nothing once the whole is compacted. -/
private theorem toMinimal_append (record : Interchange) (more : List InterchangeEntry) :
    ({ record.toMinimal with data := record.toMinimal.data ++ more } : Interchange).toMinimal =
      ({ record with data := record.data ++ more } : Interchange).toMinimal :=
  toMinimal_of_coversMessages rfl ((coversMessages_toMinimal record).1.append more)
    ((coversMessages_toMinimal record).2.append more)

/-- A nonempty sequence of imports is one import of all the entries. -/
private theorem foldl_importFile_aux : ∀ (files : List Interchange) (held : Interchange),
    files ≠ [] → files.foldl Interchange.importFile held =
      ({ held with data := held.data ++ files.flatMap (·.data) } : Interchange).toMinimal
  | [], _, nonempty => absurd rfl nonempty
  | [file], held, _ => by simp [Interchange.importFile]
  | file :: next :: rest, held, _ => by
    rw [List.foldl_cons, foldl_importFile_aux (next :: rest) _ (by simp),
      List.flatMap_cons (x := file)]
    unfold Interchange.importFile
    rw [toMinimal_append, List.append_assoc]

/-- The answer to a block when the record holds one limit. -/
private theorem checkBlockSigning_singleton (limit slot : Slot) (root : Root) :
    checkBlockSigning [{ slot := limit, signingRoot := none }] slot root =
      if limit = slot then .error (.slashableBlock slot)
      else if limit < slot then .ok () else .error (.blockSlotTooLow slot limit) := by
  by_cases same : limit = slot
  · simp [checkBlockSigning, SignedBlockRecord.conflictsWith, same, ensure, bind, Except.bind]
  · by_cases after : limit < slot <;>
    simp [checkBlockSigning, SignedBlockRecord.conflictsWith, same, ensure, bind, Except.bind,
      checkBlockSlot, minBlockSlot, isRepeatBlock, after]

/-- The answer to a vote when the record holds one pair of limits. -/
private theorem checkAttestationSigning_singleton (limitS limitT source target : Epoch)
    (root : Root) :
    -- The check of a vote against one vote limit that has no signing root.
    checkAttestationSigning
        [{ sourceEpoch := limitS, targetEpoch := limitT, signingRoot := none }]
        source target root =
      -- A vote at the target limit, surrounding it or surrounded by it, is slashable.
      if limitT = target ∨ (source < limitS ∧ limitT < target) ∨
          (limitS < source ∧ target < limitT) then .error (.slashableAttestation source target)
      -- Otherwise a source at least the source limit passes when the target is after its limit.
      else if limitS ≤ source then
        if limitT < target then .ok () else .error (.targetEpochTooLow target limitT)
      -- A source below the source limit fails.
      else .error (.sourceEpochTooLow source limitS) := by
  by_cases broken : limitT = target ∨ (source < limitS ∧ limitT < target) ∨
      (limitS < source ∧ target < limitT)
  · rw [ite_eq_left broken]
    have hit : ({ sourceEpoch := limitS, targetEpoch := limitT, signingRoot := none } :
        SignedAttestationRecord).isSlashableWith source target root = true := by
      simpa [SignedAttestationRecord.isSlashableWith, or_assoc] using broken
    simp [checkAttestationSigning, hit, ensure, bind, Except.bind]
  · rw [ite_eq_right broken]
    have miss : ({ sourceEpoch := limitS, targetEpoch := limitT, signingRoot := none } :
        SignedAttestationRecord).isSlashableWith source target root = false := by
      rw [Bool.eq_false_iff]
      intro hit
      exact broken (by simpa [SignedAttestationRecord.isSlashableWith, or_assoc] using hit)
    by_cases reaches : limitS ≤ source <;> by_cases after : limitT < target <;>
    simp [checkAttestationSigning, miss, ensure, bind, Except.bind, checkSourceEpoch,
      checkTargetEpoch, minSourceEpoch, minTargetEpoch, isRepeatAttestation, reaches, after]

/-- Slot limits that answer every block alike are equal. -/
private theorem eq_of_checkBlockSigning_eq {slots1 slots2 : Option Slot} (root : Root)
    (same : ∀ slot,
      checkBlockSigning (slots1.toList.map fun slot => { slot := slot, signingRoot := none })
          slot root =
        checkBlockSigning (slots2.toList.map fun slot => { slot := slot, signingRoot := none })
          slot root) :
    slots1 = slots2 := by
  have empty : ∀ slot, checkBlockSigning [] slot root = .ok () := fun slot => by
    simp [checkBlockSigning, checkBlockSlot, minBlockSlot, ensure, bind, Except.bind]
  cases slots1 with
  | none =>
    cases slots2 with
    | none => rfl
    | some limit =>
      have := same limit
      simp [empty, checkBlockSigning_singleton] at this
  | some limit1 =>
    cases slots2 with
    | none =>
      have := same limit1
      simp [empty, checkBlockSigning_singleton] at this
    | some limit2 =>
      have := same limit1
      simp only [Option.toList_some, List.map_cons, List.map_nil,
        checkBlockSigning_singleton] at this
      by_cases equal : limit2 = limit1
      · rw [equal]
      · by_cases after : limit2 < limit1 <;> simp [equal, after] at this

/-- Two vote limits with one target that answer every vote alike: the first source is not lower. -/
private theorem source_not_lt {sourceA sourceB target : Epoch} (root : Root)
    -- Both single-limit records give the same answer to every attestation check.
    (same : ∀ source epoch,
      checkAttestationSigning
          [{ sourceEpoch := sourceA, targetEpoch := target, signingRoot := none }]
          source epoch root =
        checkAttestationSigning
          [{ sourceEpoch := sourceB, targetEpoch := target, signingRoot := none }]
          source epoch root) :
    -- The first source limit is not strictly below the second.
    ¬sourceA < sourceB := by
  intro below
  -- Some target epoch is not the limit.
  obtain ⟨epoch, apart⟩ : ∃ epoch : Epoch, target ≠ epoch := by
    by_cases zero : target = 0
    · exact ⟨1, by rw [zero]; decide⟩
    · exact ⟨0, zero⟩
  have answer := same sourceA epoch
  rw [checkAttestationSigning_singleton, checkAttestationSigning_singleton] at answer
  have notAbove : ¬sourceB < sourceA := UInt64.not_lt.mpr (UInt64.le_of_lt below)
  have notReach : ¬sourceB ≤ sourceA := UInt64.not_le.mpr below
  have self : ¬sourceA < sourceA := UInt64.lt_irrefl _
  by_cases after : target < epoch <;>
    simp [apart, below, notAbove, notReach, self, after] at answer

/-- Epoch limits that answer every vote alike are equal. -/
private theorem eq_of_checkAttestationSigning_eq {epochs1 epochs2 : Option (Epoch × Epoch)}
    (root : Root)
    -- Both epoch-limit records give the same answer to every attestation check.
    (same : ∀ source target,
      checkAttestationSigning (epochs1.toList.map fun pair =>
          { sourceEpoch := pair.1, targetEpoch := pair.2, signingRoot := none }) source
          target root =
        checkAttestationSigning (epochs2.toList.map fun pair =>
          { sourceEpoch := pair.1, targetEpoch := pair.2, signingRoot := none }) source
          target root) :
    -- The two epoch-limit options are equal.
    epochs1 = epochs2 := by
  have empty : ∀ source target, checkAttestationSigning [] source target root = .ok () :=
    fun _ _ => by
      simp [checkAttestationSigning, checkSourceEpoch, checkTargetEpoch, minSourceEpoch,
        minTargetEpoch, ensure, bind, Except.bind]
  cases epochs1 with
  | none =>
    cases epochs2 with
    | none => rfl
    | some limit =>
      have := same limit.1 limit.2
      simp [empty, checkAttestationSigning_singleton] at this
  | some limit1 =>
    cases epochs2 with
    | none =>
      have := same limit1.1 limit1.2
      simp [empty, checkAttestationSigning_singleton] at this
    | some limit2 =>
      obtain ⟨source1, target1⟩ := limit1
      obtain ⟨source2, target2⟩ := limit2
      simp only [Option.toList_some, List.map_cons, List.map_nil] at same
      have targets : target1 = target2 := by
        apply Classical.byContradiction
        intro apart
        have answer := same source1 target2
        rw [checkAttestationSigning_singleton, checkAttestationSigning_singleton] at answer
        have self : ¬source1 < source1 := UInt64.lt_irrefl _
        by_cases after : target1 < target2 <;>
          simp [apart, self, after] at answer
      subst targets
      have notBelow := source_not_lt root same
      have notAbove := source_not_lt root fun source epoch => (same source epoch).symm
      rw [UInt64.le_antisymm (UInt64.not_lt.mp notAbove) (UInt64.not_lt.mp notBelow)]

/-- A record names a key exactly when its one pass finds limits for it. -/
private theorem namesKey_eq_isSome_limits (record : Interchange) (key : BLSPubkey) :
    record.namesKey key = record.limits[key]?.isSome := by
  have exact := exactLimits_limits record key
  rw [Bool.eq_iff_iff]
  unfold Interchange.namesKey
  rw [List.any_eq_true]
  constructor
  · rintro ⟨entry, member, named⟩
    cases found : record.limits[key]? with
    | none => exact absurd (of_decide_eq_true named) (exact.absent found entry member)
    | some value => rfl
  · intro found
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨entry, member, named⟩ := exact.present value found
    exact ⟨entry, member, decide_eq_true named⟩

/-- The compact record names exactly the keys of the record. -/
private theorem namesKey_toMinimal (record : Interchange) (key : BLSPubkey) :
    record.toMinimal.namesKey key = record.namesKey key := by
  obtain ⟨there, back⟩ := coversMessages_toMinimal record
  rw [Bool.eq_iff_iff]
  unfold Interchange.namesKey
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨entry, member, rfl⟩
    exact there.named entry member
  · rintro ⟨entry, member, rfl⟩
    exact back.named entry member

/-- Any nonempty sequence of minimal imports equals one compaction of all entries. -/
theorem foldl_importFile
    -- The starting record and the files imported in order.
    {held : Interchange} {files : List Interchange}
    -- At least one file is imported.
    (nonempty : files ≠ []) :
    -- Folding minimal imports equals compacting the starting data with every file entry.
    files.foldl Interchange.importFile held =
      ({ held with data := held.data ++ files.flatMap (·.data) } : Interchange).toMinimal :=
  foldl_importFile_aux files held nonempty

/-- Two signers with records of one chain that see the same entries end with the same record. -/
theorem foldl_importFile_eq_of_mem_iff
    -- The starting records and imported files of the two signers.
    {held1 held2 : Interchange} {files1 files2 : List Interchange}
    -- Both signers import at least one file.
    (nonempty1 : files1 ≠ []) (nonempty2 : files2 ≠ [])
    -- Both starting records belong to the same chain.
    (chain : held1.genesisValidatorsRoot = held2.genesisValidatorsRoot)
    -- The entries held and imported, taken together, form the same set for both signers.
    (entries : ∀ entry, entry ∈ held1.data ++ files1.flatMap (·.data) ↔
      entry ∈ held2.data ++ files2.flatMap (·.data)) :
    -- Both signers arrive at the same record.
    files1.foldl Interchange.importFile held1 = files2.foldl Interchange.importFile held2 := by
  rw [foldl_importFile nonempty1, foldl_importFile nonempty2]
  exact toMinimal_of_coversMessages chain (.of_subset fun entry => (entries entry).mp)
    (.of_subset fun entry => (entries entry).mpr)

/-- Two compact records are equal exactly when they share chain, keys and every signing answer.

The answers are compared in full, errors included. -/
theorem toMinimal_eq_iff
    -- The two interchange records being compared after compaction.
    (left right : Interchange) :
    -- Their compact records are equal exactly when the four parts below match.
    left.toMinimal = right.toMinimal ↔
      -- Both records belong to the same chain.
      left.genesisValidatorsRoot = right.genesisValidatorsRoot ∧
      -- Both records name the same validator keys.
      (∀ key, left.namesKey key = right.namesKey key) ∧
      -- Both compact records give the same answer to every block signing request.
      (∀ key slot root, left.toMinimal.checkBlock key slot root =
        right.toMinimal.checkBlock key slot root) ∧
      -- Both compact records give the same answer to every attestation signing request.
      (∀ key source target root, left.toMinimal.checkAttestation key source target root =
        right.toMinimal.checkAttestation key source target root) := by
  constructor
  · intro same
    have chain := congrArg Interchange.genesisValidatorsRoot same
    refine ⟨chain, fun key => ?_, ?_, ?_⟩
    · rw [← namesKey_toMinimal left, ← namesKey_toMinimal right, same]
    · intro key slot root
      rw [same]
    · intro key source target root
      rw [same]
  · rintro ⟨chain, named, blocks, votes⟩
    refine toMinimal_congr chain fun key => ?_
    have sameName := named key
    rw [namesKey_eq_isSome_limits, namesKey_eq_isSome_limits] at sameName
    have slots : (left.limits[key]?.getD (none, none)).1 =
        (right.limits[key]?.getD (none, none)).1 := by
      refine eq_of_checkBlockSigning_eq left.genesisValidatorsRoot fun slot => ?_
      have answer := blocks key slot left.genesisValidatorsRoot
      unfold Interchange.checkBlock at answer
      rw [(blocksOf_attestationsOf_toMinimal left key).1,
        (blocksOf_attestationsOf_toMinimal right key).1] at answer
      exact answer
    have epochs : (left.limits[key]?.getD (none, none)).2 =
        (right.limits[key]?.getD (none, none)).2 := by
      refine eq_of_checkAttestationSigning_eq left.genesisValidatorsRoot fun source target => ?_
      have answer := votes key source target left.genesisValidatorsRoot
      unfold Interchange.checkAttestation at answer
      rw [(blocksOf_attestationsOf_toMinimal left key).2,
        (blocksOf_attestationsOf_toMinimal right key).2] at answer
      exact answer
    cases found1 : left.limits[key]? <;> cases found2 : right.limits[key]? <;>
      simp only [found1, found2, Option.getD_none, Option.getD_some, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, Bool.true_eq_false, Option.some.injEq]
        at slots epochs sameName ⊢
    exact Prod.ext slots epochs

end EthLib.Consensus.Interchange
