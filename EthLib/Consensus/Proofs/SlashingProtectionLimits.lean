module

public import EthLib.Consensus.Proofs.ValidatorClientContracts
public import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the limits of a slashing protection record are exact

The one pass over a record keeps, for each key, the [greatest slot and epochs][minimal] it holds.

Each limit is held by some entry of the key, and bounds every entry of the key.

The messages of each key in the compact record are then these limits, without a signing root.

[minimal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3076.md#advice-for-minimal-databases
-/

@[expose] public section

namespace EthLib.Consensus.Interchange

open EthLib EthLib.Base EthLib.Consensus EthLib.Cryptography.Bls

/-- Some entry of the key holds a block at the slot. -/
def HoldsBlockSlot (data : List InterchangeEntry) (key : BLSPubkey) (slot : Slot) : Prop :=
  ∃ entry ∈ data, entry.pubkey = key ∧ ∃ block ∈ entry.signedBlocks, block.slot = slot

/-- Some entry of the key holds a vote with the source epoch. -/
def HoldsSourceEpoch (data : List InterchangeEntry) (key : BLSPubkey) (epoch : Epoch) : Prop :=
  ∃ entry ∈ data, entry.pubkey = key ∧ ∃ vote ∈ entry.signedAttestations, vote.sourceEpoch = epoch

/-- Some entry of the key holds a vote with the target epoch. -/
def HoldsTargetEpoch (data : List InterchangeEntry) (key : BLSPubkey) (epoch : Epoch) : Prop :=
  ∃ entry ∈ data, entry.pubkey = key ∧ ∃ vote ∈ entry.signedAttestations, vote.targetEpoch = epoch

/-- The limits of one key: each is the greatest value that the entries of the key hold. -/
structure ExactLimits (data : List InterchangeEntry) (key : BLSPubkey)
    (found : Option (Option Slot × Option (Epoch × Epoch))) : Prop where
  /-- No limits means that no entry names the key. -/
  absent : found = none → ∀ entry ∈ data, entry.pubkey ≠ key
  /-- Limits mean that some entry names the key. -/
  present : ∀ value, found = some value → ∃ entry ∈ data, entry.pubkey = key
  /-- No slot limit means that the key holds no block. -/
  noSlot : ∀ epochs, found = some (none, epochs) → ∀ slot, ¬HoldsBlockSlot data key slot
  /-- A slot limit is the slot of a block of the key, and at least every such slot. -/
  slot : ∀ limit epochs, found = some (some limit, epochs) →
    HoldsBlockSlot data key limit ∧ ∀ slot, HoldsBlockSlot data key slot → slot ≤ limit
  /-- No epoch limits means that the key holds no vote. -/
  noEpochs : ∀ slots, found = some (slots, none) →
    (∀ epoch, ¬HoldsSourceEpoch data key epoch) ∧ ∀ epoch, ¬HoldsTargetEpoch data key epoch
  /-- Each epoch limit is that of a vote of the key, and at least that of every vote, on its own. -/
  epochs : ∀ slots source target, found = some (slots, some (source, target)) →
    (HoldsSourceEpoch data key source ∧
        ∀ epoch, HoldsSourceEpoch data key epoch → epoch ≤ source) ∧
      HoldsTargetEpoch data key target ∧ ∀ epoch, HoldsTargetEpoch data key epoch → epoch ≤ target

/-- A slot limit raised over some blocks is the start or one of their slots, above all of them. -/
private theorem foldl_raiseSlotLimit_bounds (blocks : List SignedBlockRecord)
    (start : Option Slot) :
    -- No limit results exactly when there is no start and no block.
    (blocks.foldl raiseSlotLimit start = none ↔ start = none ∧ blocks = []) ∧
      ∀ limit, blocks.foldl raiseSlotLimit start = some limit →
        -- The limit is the start or the slot of one of the blocks.
        (start = some limit ∨ ∃ block ∈ blocks, block.slot = limit) ∧
          -- The limit is at least the start and the slot of every block.
          (∀ old, start = some old → old ≤ limit) ∧ ∀ block ∈ blocks, block.slot ≤ limit := by
  rw [EthLib.Consensus.foldl_raiseSlotLimit]
  refine ⟨by cases start <;> simp, fun limit found => ?_⟩
  obtain ⟨member, above⟩ := List.max?_eq_some_iff.mp found
  refine ⟨?_, fun old held => above old (by simp [held]),
    fun block kept => above _ (List.mem_append_right _ (List.mem_map_of_mem kept))⟩
  rcases List.mem_append.mp member with own | slot
  · cases start with
    | none => simp at own
    | some old =>
      simp only [Option.toList_some, List.mem_singleton] at own
      exact .inl (by rw [own])
  · exact .inr (List.mem_map.mp slot)

/-- Epoch limits raised over some votes are, each on its own, the start or a vote, above all. -/
private theorem foldl_raiseEpochLimits_bounds (votes : List SignedAttestationRecord)
    (start : Option (Epoch × Epoch)) :
    -- No limits result exactly when there is no start and no vote.
    (votes.foldl raiseEpochLimits start = none ↔ start = none ∧ votes = []) ∧
      ∀ source target, votes.foldl raiseEpochLimits start = some (source, target) →
        -- The source limit is the start's or that of one of the votes.
        ((∃ other, start = some (source, other)) ∨ ∃ vote ∈ votes, vote.sourceEpoch = source) ∧
        -- The target limit is the start's or that of one of the votes.
        ((∃ other, start = some (other, target)) ∨ ∃ vote ∈ votes, vote.targetEpoch = target) ∧
        -- The limits are at least those of the start and of every vote.
        (∀ old1 old2, start = some (old1, old2) → old1 ≤ source ∧ old2 ≤ target) ∧
        ∀ vote ∈ votes, vote.sourceEpoch ≤ source ∧ vote.targetEpoch ≤ target := by
  obtain ⟨sources, targets⟩ := EthLib.Consensus.foldl_raiseEpochLimits votes start
  refine ⟨?_, fun source target found => ?_⟩
  · rw [← Option.map_eq_none_iff (f := Prod.fst), sources]
    cases start <;> simp
  · rw [found, Option.map_some] at sources targets
    obtain ⟨memberS, aboveS⟩ := List.max?_eq_some_iff.mp sources.symm
    obtain ⟨memberT, aboveT⟩ := List.max?_eq_some_iff.mp targets.symm
    refine ⟨?_, ?_, fun old1 old2 held => ⟨aboveS _ (by simp [held]), aboveT _ (by simp [held])⟩,
      fun vote kept => ⟨aboveS _ (List.mem_append_right _ (List.mem_map_of_mem kept)),
        aboveT _ (List.mem_append_right _ (List.mem_map_of_mem kept))⟩⟩
    · rcases List.mem_append.mp memberS with own | epoch
      · cases start with
        | none => simp at own
        | some old =>
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at own
          exact .inl ⟨old.2, by rw [own]⟩
      · exact .inr (List.mem_map.mp epoch)
    · rcases List.mem_append.mp memberT with own | epoch
      · cases start with
        | none => simp at own
        | some old =>
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at own
          exact .inl ⟨old.1, by rw [own]⟩
      · exact .inr (List.mem_map.mp epoch)

/-- One more entry of another key leaves the limits of a key exact. -/
private theorem ExactLimits.append_of_ne {data : List InterchangeEntry} {key : BLSPubkey}
    {found : Option (Option Slot × Option (Epoch × Epoch))} (exact : ExactLimits data key found)
    {entry : InterchangeEntry} (apart : entry.pubkey ≠ key) :
    ExactLimits (data ++ [entry]) key found := by
  have slots : ∀ slot,
      HoldsBlockSlot (data ++ [entry]) key slot ↔ HoldsBlockSlot data key slot := by
    simp [HoldsBlockSlot, or_and_right, exists_or, apart]
  have sources : ∀ epoch,
      HoldsSourceEpoch (data ++ [entry]) key epoch ↔ HoldsSourceEpoch data key epoch := by
    simp [HoldsSourceEpoch, or_and_right, exists_or, apart]
  have targets : ∀ epoch,
      HoldsTargetEpoch (data ++ [entry]) key epoch ↔ HoldsTargetEpoch data key epoch := by
    simp [HoldsTargetEpoch, or_and_right, exists_or, apart]
  constructor
  · intro none other member
    rcases List.mem_append.mp member with member | member
    · exact exact.absent none other member
    · rw [List.mem_singleton.mp member]
      exact apart
  · intro value same
    obtain ⟨other, member, named⟩ := exact.present value same
    exact ⟨other, List.mem_append_left _ member, named⟩
  · simpa only [slots] using exact.noSlot
  · simpa only [slots] using exact.slot
  · simpa only [sources, targets] using exact.noEpochs
  · simpa only [sources, targets] using exact.epochs

/-- One more entry of a key raises its limits to the exact ones. -/
private theorem ExactLimits.append_self {data : List InterchangeEntry} {entry : InterchangeEntry}
    {found : Option (Option Slot × Option (Epoch × Epoch))}
    (exact : ExactLimits data entry.pubkey found) :
    ExactLimits (data ++ [entry]) entry.pubkey
      (some (entry.raiseLimits (found.getD (none, none)))) := by
  have slots : ∀ slot, HoldsBlockSlot (data ++ [entry]) entry.pubkey slot ↔
      HoldsBlockSlot data entry.pubkey slot ∨ ∃ block ∈ entry.signedBlocks, block.slot = slot := by
    simp [HoldsBlockSlot, or_and_right, exists_or]
  have sources : ∀ epoch, HoldsSourceEpoch (data ++ [entry]) entry.pubkey epoch ↔
      HoldsSourceEpoch data entry.pubkey epoch ∨
        ∃ vote ∈ entry.signedAttestations, vote.sourceEpoch = epoch := by
    simp [HoldsSourceEpoch, or_and_right, exists_or]
  have targets : ∀ epoch, HoldsTargetEpoch (data ++ [entry]) entry.pubkey epoch ↔
      HoldsTargetEpoch data entry.pubkey epoch ∨
        ∃ vote ∈ entry.signedAttestations, vote.targetEpoch = epoch := by
    simp [HoldsTargetEpoch, or_and_right, exists_or]
  -- The limits held before the entry, with none for a key not seen.
  obtain ⟨held, isHeld⟩ : ∃ held, found.getD (none, none) = held := ⟨_, rfl⟩
  obtain ⟨heldSlot, heldEpochs⟩ := held
  have noSlot : heldSlot = none → ∀ slot, ¬HoldsBlockSlot data entry.pubkey slot := by
    rintro rfl slot seen
    cases found with
    | none =>
      obtain ⟨other, member, named, -⟩ := seen
      exact exact.absent rfl other member named
    | some value =>
      rw [Option.getD_some] at isHeld
      subst isHeld
      exact exact.noSlot _ rfl slot seen
  have someSlot : ∀ limit, heldSlot = some limit → HoldsBlockSlot data entry.pubkey limit ∧
      ∀ slot, HoldsBlockSlot data entry.pubkey slot → slot ≤ limit := by
    rintro limit rfl
    cases found with
    | none => simp at isHeld
    | some value =>
      rw [Option.getD_some] at isHeld
      subst isHeld
      exact exact.slot _ _ rfl
  have noEpochs : heldEpochs = none → (∀ epoch, ¬HoldsSourceEpoch data entry.pubkey epoch) ∧
      ∀ epoch, ¬HoldsTargetEpoch data entry.pubkey epoch := by
    rintro rfl
    cases found with
    | none =>
      exact ⟨fun _ ⟨other, member, named, _⟩ => exact.absent rfl other member named,
        fun _ ⟨other, member, named, _⟩ => exact.absent rfl other member named⟩
    | some value =>
      rw [Option.getD_some] at isHeld
      subst isHeld
      exact exact.noEpochs _ rfl
  have someEpochs : ∀ source target, heldEpochs = some (source, target) →
      (HoldsSourceEpoch data entry.pubkey source ∧
        ∀ epoch, HoldsSourceEpoch data entry.pubkey epoch → epoch ≤ source) ∧
      HoldsTargetEpoch data entry.pubkey target ∧
        ∀ epoch, HoldsTargetEpoch data entry.pubkey epoch → epoch ≤ target := by
    rintro source target rfl
    cases found with
    | none => simp at isHeld
    | some value =>
      rw [Option.getD_some] at isHeld
      subst isHeld
      exact exact.epochs _ _ _ rfl
  rw [isHeld]
  obtain ⟨slotEmpty, slotFull⟩ := foldl_raiseSlotLimit_bounds entry.signedBlocks heldSlot
  obtain ⟨epochEmpty, epochFull⟩ :=
    foldl_raiseEpochLimits_bounds entry.signedAttestations heldEpochs
  constructor
  · intro none
    cases none
  · exact fun _ _ => ⟨entry, List.mem_append_right _ List.mem_cons_self, rfl⟩
  · intro epochs same slot
    obtain ⟨before, empty⟩ := slotEmpty.mp (congrArg Prod.fst (Option.some.inj same))
    rw [slots, empty]
    simpa using noSlot before slot
  · intro limit epochs same
    obtain ⟨origin, above, rests⟩ := slotFull limit (congrArg Prod.fst (Option.some.inj same))
    refine ⟨(slots _).mpr (origin.imp_left fun held => (someSlot _ held).1), fun slot seen => ?_⟩
    rcases (slots _).mp seen with seen | ⟨block, member, rfl⟩
    · cases held : heldSlot with
      | none => exact absurd seen (noSlot held slot)
      | some old => exact UInt64.le_trans ((someSlot old held).2 slot seen) (above old held)
    · exact rests block member
  · intro slots' same
    obtain ⟨before, empty⟩ := epochEmpty.mp (congrArg Prod.snd (Option.some.inj same))
    simp only [sources, targets, empty]
    simpa using noEpochs before
  · intro slots' source target same
    obtain ⟨originS, originT, above, rests⟩ :=
      epochFull source target (congrArg Prod.snd (Option.some.inj same))
    refine ⟨⟨(sources _).mpr (originS.imp_left fun ⟨_, held⟩ => (someEpochs _ _ held).1.1),
      fun epoch seen => ?_⟩, (targets _).mpr
        (originT.imp_left fun ⟨_, held⟩ => (someEpochs _ _ held).2.1), fun epoch seen => ?_⟩
    · rcases (sources _).mp seen with seen | ⟨vote, member, rfl⟩
      · cases held : heldEpochs with
        | none => exact absurd seen ((noEpochs held).1 epoch)
        | some old =>
          exact UInt64.le_trans ((someEpochs old.1 old.2 held).1.2 epoch seen)
            (above old.1 old.2 held).1
      · exact (rests vote member).1
    · rcases (targets _).mp seen with seen | ⟨vote, member, rfl⟩
      · cases held : heldEpochs with
        | none => exact absurd seen ((noEpochs held).2 epoch)
        | some old =>
          exact UInt64.le_trans ((someEpochs old.1 old.2 held).2.2 epoch seen)
            (above old.1 old.2 held).2
      · exact (rests vote member).2

/-- The limits that the one pass over a record finds are the exact ones of each key. -/
theorem exactLimits_limits (record : Interchange) (key : BLSPubkey) :
    ExactLimits record.data key record.limits[key]? := by
  -- The entries read so far, with the limits found for them.
  have steps : ∀ (rest read : List InterchangeEntry)
      (found : Std.TreeMap BLSPubkey (Option Slot × Option (Epoch × Epoch))),
      (∀ key : BLSPubkey, ExactLimits read key found[key]?) →
      ∀ key : BLSPubkey, ExactLimits (read ++ rest) key
        (rest.foldl (init := found) fun limits entry =>
          limits.insert entry.pubkey (entry.raiseLimits
            (limits.getD entry.pubkey (none, none))))[key]? := by
    intro rest
    induction rest with
    | nil =>
      intro read found exact key
      simpa using exact key
    | cons entry rest ih =>
      intro read found exact key
      rw [List.foldl_cons, List.append_cons]
      refine ih _ _ (fun key => ?_) key
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i same
        cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
        rw [Std.TreeMap.getD_eq_getD_getElem?]
        exact (exact _).append_self
      · rename_i apart
        exact (exact key).append_of_ne fun same =>
          apart (by rw [same]; exact Std.ReflCmp.compare_self)
  have start : ∀ key : BLSPubkey, ExactLimits [] key
      (∅ : Std.TreeMap BLSPubkey (Option Slot × Option (Epoch × Epoch)))[key]? := by
    intro key
    rw [Std.TreeMap.getElem?_emptyc]
    constructor <;> simp
  have done := steps record.data [] ∅ start key
  rw [List.nil_append] at done
  exact done

/-- An entry of a compact record holds the limits of its key. -/
theorem mem_toMinimal {record : Interchange} {entry : InterchangeEntry} :
    entry ∈ record.toMinimal.data ↔ ∃ slots epochs,
      record.limits[entry.pubkey]? = some (slots, epochs) ∧
        entry.signedBlocks = slots.toList.map (fun slot => { slot := slot, signingRoot := none }) ∧
        entry.signedAttestations = epochs.toList.map (fun pair =>
          { sourceEpoch := pair.1, targetEpoch := pair.2, signingRoot := none }) := by
  unfold Interchange.toMinimal
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨key, slots, epochs⟩, listed, rfl⟩
    exact ⟨slots, epochs, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed, rfl, rfl⟩
  · rintro ⟨slots, epochs, found, blocks, votes⟩
    refine ⟨(entry.pubkey, slots, epochs),
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, ?_⟩
    cases entry
    simp only at found blocks votes ⊢
    rw [blocks, votes]

/-- A list of pairs with distinct keys holds one pair of a key at most. -/
private theorem filter_fst_eq_of_pairwise {β : Type} (key : BLSPubkey)
    (pairs : List (BLSPubkey × β))
    (distinct : pairs.Pairwise fun a b => ¬compare a.1 b.1 = .eq) :
    (∀ value, (key, value) ∈ pairs →
      pairs.filter (fun pair => decide (pair.1 = key)) = [(key, value)]) ∧
    ((∀ value, (key, value) ∉ pairs) →
      pairs.filter (fun pair => decide (pair.1 = key)) = []) := by
  induction pairs with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    obtain ⟨found, missing⟩ := ih distinct
    constructor
    · intro value member
      rcases List.mem_cons.mp member with rfl | member
      · rw [List.filter_cons_of_pos (by simp), missing]
        intro other member
        exact apart _ member Std.ReflCmp.compare_self
      · rw [List.filter_cons_of_neg, found value member]
        intro same
        have same : pair.1 = key := by simpa using same
        exact apart _ member (by rw [same]; exact Std.ReflCmp.compare_self)
    · intro absent
      rw [List.filter_cons_of_neg, missing fun value member =>
        absent value (List.mem_cons_of_mem _ member)]
      intro same
      have same : pair.1 = key := by simpa using same
      exact absent pair.2 (by rw [← same]; exact List.mem_cons_self)

/-- The messages of a key in a compact record are its limits, without a root. -/
private theorem messagesOf_toMinimal (record : Interchange) (key : BLSPubkey) :
    -- The blocks of the key are its single slot limit, if any.
    record.toMinimal.blocksOf key =
        ((record.limits[key]?.getD (none, none)).1.toList.map fun slot =>
          { slot := slot, signingRoot := none }) ∧
      -- The votes of the key are its single epoch-limit pair, if any.
      record.toMinimal.attestationsOf key =
        ((record.limits[key]?.getD (none, none)).2.toList.map fun pair =>
          { sourceEpoch := pair.1, targetEpoch := pair.2, signingRoot := none }) := by
  obtain ⟨found, missing⟩ := filter_fst_eq_of_pairwise key _ record.limits.distinct_keys_toList
  unfold Interchange.blocksOf Interchange.attestationsOf Interchange.toMinimal
  simp only [List.filter_map, Function.comp_def]
  cases value : record.limits[key]? with
  | none =>
    have empty := missing fun other member => by
      rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, value] at member
      cases member
    constructor <;> rw [empty] <;> rfl
  | some limits =>
    have one := found limits (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr value)
    constructor <;> rw [one] <;> simp

/-- The blocks of a key in a compact record are its slot limit, if any, without a root. -/
theorem blocksOf_toMinimal_eq (record : Interchange) (key : BLSPubkey) :
    record.toMinimal.blocksOf key =
      ((record.limits[key]?.getD (none, none)).1.toList.map fun slot =>
        { slot := slot, signingRoot := none }) :=
  (messagesOf_toMinimal record key).1

/-- The votes of a key in a compact record are its epoch limits, if any, without a root. -/
theorem attestationsOf_toMinimal_eq (record : Interchange) (key : BLSPubkey) :
    record.toMinimal.attestationsOf key =
      ((record.limits[key]?.getD (none, none)).2.toList.map fun pair =>
        { sourceEpoch := pair.1, targetEpoch := pair.2, signingRoot := none }) :=
  (messagesOf_toMinimal record key).2

end EthLib.Consensus.Interchange
