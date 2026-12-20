module

public import EthLib.Consensus.SlashingProtection
import EthLib.Base.Proofs.Json.Document

/-!
# Proofs: slashing protection imports converge and compact records are canonical

Any nonempty sequence of EIP-3076 minimal imports equals one compaction of all the entries.

File order, batching, repetition and starting record do not change the result on one chain.

Two compact records agree iff they share a chain, name the same keys and give the same answers.
-/

@[expose] public section

namespace EthLib.Consensus.Interchange

open EthLib EthLib.Base EthLib.Consensus EthLib.Cryptography.Bls
open EthLib.Consensus.Interchange

/-- A slot of a block that some entry of the key holds. -/
private def SlotAt (data : List InterchangeEntry) (key : BLSPubkey) (slot : Slot) : Prop :=
  ∃ entry ∈ data, entry.pubkey = key ∧ ∃ block ∈ entry.signedBlocks, block.slot = slot

/-- A source epoch of a vote that some entry of the key holds. -/
private def SourceAt (data : List InterchangeEntry) (key : BLSPubkey) (epoch : Epoch) : Prop :=
  ∃ entry ∈ data, entry.pubkey = key ∧ ∃ vote ∈ entry.signedAttestations, vote.sourceEpoch = epoch

/-- A target epoch of a vote that some entry of the key holds. -/
private def TargetAt (data : List InterchangeEntry) (key : BLSPubkey) (epoch : Epoch) : Prop :=
  ∃ entry ∈ data, entry.pubkey = key ∧ ∃ vote ∈ entry.signedAttestations, vote.targetEpoch = epoch

/-- The limits of one key: each is the greatest value that the entries of the key hold. -/
private structure Exact (data : List InterchangeEntry) (key : BLSPubkey)
    (found : Option (Option Slot × Option (Epoch × Epoch))) : Prop where
  absent : found = none → ∀ entry ∈ data, entry.pubkey ≠ key
  present : ∀ value, found = some value → ∃ entry ∈ data, entry.pubkey = key
  noSlot : ∀ epochs, found = some (none, epochs) → ∀ slot, ¬SlotAt data key slot
  slot : ∀ limit epochs, found = some (some limit, epochs) →
    SlotAt data key limit ∧ ∀ slot, SlotAt data key slot → slot ≤ limit
  noEpochs : ∀ slots, found = some (slots, none) →
    (∀ epoch, ¬SourceAt data key epoch) ∧ ∀ epoch, ¬TargetAt data key epoch
  epochs : ∀ slots source target, found = some (slots, some (source, target)) →
    (SourceAt data key source ∧ ∀ epoch, SourceAt data key epoch → epoch ≤ source) ∧
      TargetAt data key target ∧ ∀ epoch, TargetAt data key epoch → epoch ≤ target

/-- The greatest slot of some blocks above a starting limit. -/
private theorem slots_fold (blocks : List SignedBlockRecord) : ∀ start : Option Slot,
    (blocks.foldl raiseSlotLimit start = none ↔ start = none ∧ blocks = []) ∧
      ∀ limit, blocks.foldl raiseSlotLimit start = some limit →
        (start = some limit ∨ ∃ block ∈ blocks, block.slot = limit) ∧
          (∀ old, start = some old → old ≤ limit) ∧ ∀ block ∈ blocks, block.slot ≤ limit := by
  induction blocks with
  | nil =>
    intro start
    refine ⟨by simp, fun limit same => ⟨.inl same, fun old held => ?_, by simp⟩⟩
    simp only [List.foldl_nil] at same
    rw [held, Option.some.injEq] at same
    exact same ▸ UInt64.le_refl _
  | cons block rest ih =>
    intro start
    rw [List.foldl_cons]
    obtain ⟨empty, full⟩ := ih (raiseSlotLimit start block)
    refine ⟨by rw [empty]; simp [raiseSlotLimit], fun limit same => ?_⟩
    obtain ⟨origin, above, rests⟩ := full limit same
    cases start with
    | none =>
      have own : block.slot ≤ limit := above _ rfl
      refine ⟨.inr ?_, by simp, ?_⟩
      · rcases origin with origin | ⟨other, member, same⟩
        · exact ⟨block, List.mem_cons_self, Option.some.inj origin⟩
        · exact ⟨other, List.mem_cons_of_mem _ member, same⟩
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact own
        · exact rests other member
    | some old =>
      have both : max old block.slot ≤ limit := above _ rfl
      have left : old ≤ limit := UInt64.le_trans Std.left_le_max both
      have right : block.slot ≤ limit := UInt64.le_trans Std.right_le_max both
      refine ⟨?_, ?_, ?_⟩
      · rcases origin with origin | ⟨other, member, same⟩
        · have origin : max old block.slot = limit := Option.some.inj origin
          rcases Std.max_eq_or (a := old) (b := block.slot) with pick | pick
          · exact .inl (by rw [← origin, pick])
          · exact .inr ⟨block, List.mem_cons_self, by rw [← origin, pick]⟩
        · exact .inr ⟨other, List.mem_cons_of_mem _ member, same⟩
      · rintro _ ⟨⟩
        exact left
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact right
        · exact rests other member

/-- The greatest source and target epochs of some votes above starting limits. -/
private theorem epochs_fold (votes : List SignedAttestationRecord) :
    -- Any starting source and target epoch limits.
    ∀ start : Option (Epoch × Epoch),
    -- No limit results iff both the starting limit and vote list are empty.
    (votes.foldl raiseEpochLimits start = none ↔ start = none ∧ votes = []) ∧
      -- Any resulting limit is witnessed by the start or a vote and bounds all of them.
      ∀ source target, votes.foldl raiseEpochLimits start = some (source, target) →
        ((∃ other, start = some (source, other)) ∨ ∃ vote ∈ votes, vote.sourceEpoch = source) ∧
        ((∃ other, start = some (other, target)) ∨ ∃ vote ∈ votes, vote.targetEpoch = target) ∧
        (∀ old1 old2, start = some (old1, old2) → old1 ≤ source ∧ old2 ≤ target) ∧
        ∀ vote ∈ votes, vote.sourceEpoch ≤ source ∧ vote.targetEpoch ≤ target := by
  induction votes with
  | nil =>
    intro start
    refine ⟨by simp, fun source target same => ?_⟩
    simp only [List.foldl_nil] at same
    subst same
    refine ⟨.inl ⟨_, rfl⟩, .inl ⟨_, rfl⟩, ?_, by simp⟩
    rintro _ _ ⟨⟩
    exact ⟨UInt64.le_refl _, UInt64.le_refl _⟩
  | cons vote rest ih =>
    intro start
    rw [List.foldl_cons]
    obtain ⟨empty, full⟩ := ih (raiseEpochLimits start vote)
    refine ⟨by rw [empty]; simp [raiseEpochLimits], fun source target same => ?_⟩
    obtain ⟨originS, originT, above, rests⟩ := full source target same
    cases start with
    | none =>
      have own := above _ _ rfl
      refine ⟨.inr ?_, .inr ?_, by simp, ?_⟩
      · rcases originS with ⟨_, origin⟩ | ⟨other, member, same⟩
        · exact ⟨vote, List.mem_cons_self, congrArg Prod.fst (Option.some.inj origin)⟩
        · exact ⟨other, List.mem_cons_of_mem _ member, same⟩
      · rcases originT with ⟨_, origin⟩ | ⟨other, member, same⟩
        · exact ⟨vote, List.mem_cons_self, congrArg Prod.snd (Option.some.inj origin)⟩
        · exact ⟨other, List.mem_cons_of_mem _ member, same⟩
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact own
        · exact rests other member
    | some old =>
      obtain ⟨oldS, oldT⟩ := old
      have both : max oldS vote.sourceEpoch ≤ source ∧ max oldT vote.targetEpoch ≤ target :=
        above _ _ rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases originS with ⟨_, origin⟩ | ⟨other, member, same⟩
        · have origin : max oldS vote.sourceEpoch = source :=
            congrArg Prod.fst (Option.some.inj origin)
          rcases Std.max_eq_or (a := oldS) (b := vote.sourceEpoch) with pick | pick
          · exact .inl ⟨oldT, by rw [← origin, pick]⟩
          · exact .inr ⟨vote, List.mem_cons_self, by rw [← origin, pick]⟩
        · exact .inr ⟨other, List.mem_cons_of_mem _ member, same⟩
      · rcases originT with ⟨_, origin⟩ | ⟨other, member, same⟩
        · have origin : max oldT vote.targetEpoch = target :=
            congrArg Prod.snd (Option.some.inj origin)
          rcases Std.max_eq_or (a := oldT) (b := vote.targetEpoch) with pick | pick
          · exact .inl ⟨oldS, by rw [← origin, pick]⟩
          · exact .inr ⟨vote, List.mem_cons_self, by rw [← origin, pick]⟩
        · exact .inr ⟨other, List.mem_cons_of_mem _ member, same⟩
      · rintro _ _ ⟨⟩
        exact ⟨UInt64.le_trans Std.left_le_max both.1, UInt64.le_trans Std.left_le_max both.2⟩
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨UInt64.le_trans Std.right_le_max both.1,
            UInt64.le_trans Std.right_le_max both.2⟩
        · exact rests other member

/-- One more entry of another key leaves the limits of a key exact. -/
private theorem Exact.other {data : List InterchangeEntry} {key : BLSPubkey}
    {found : Option (Option Slot × Option (Epoch × Epoch))} (exact : Exact data key found)
    {entry : InterchangeEntry} (apart : entry.pubkey ≠ key) :
    Exact (data ++ [entry]) key found := by
  have slots : ∀ slot, SlotAt (data ++ [entry]) key slot ↔ SlotAt data key slot := by
    simp [SlotAt, or_and_right, exists_or, apart]
  have sources : ∀ epoch, SourceAt (data ++ [entry]) key epoch ↔ SourceAt data key epoch := by
    simp [SourceAt, or_and_right, exists_or, apart]
  have targets : ∀ epoch, TargetAt (data ++ [entry]) key epoch ↔ TargetAt data key epoch := by
    simp [TargetAt, or_and_right, exists_or, apart]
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
private theorem Exact.own {data : List InterchangeEntry} {entry : InterchangeEntry}
    {found : Option (Option Slot × Option (Epoch × Epoch))}
    (exact : Exact data entry.pubkey found) :
    Exact (data ++ [entry]) entry.pubkey
      (some (entry.raiseLimits (found.getD (none, none)))) := by
  have slots : ∀ slot, SlotAt (data ++ [entry]) entry.pubkey slot ↔
      SlotAt data entry.pubkey slot ∨ ∃ block ∈ entry.signedBlocks, block.slot = slot := by
    simp [SlotAt, or_and_right, exists_or]
  have sources : ∀ epoch, SourceAt (data ++ [entry]) entry.pubkey epoch ↔
      SourceAt data entry.pubkey epoch ∨
        ∃ vote ∈ entry.signedAttestations, vote.sourceEpoch = epoch := by
    simp [SourceAt, or_and_right, exists_or]
  have targets : ∀ epoch, TargetAt (data ++ [entry]) entry.pubkey epoch ↔
      TargetAt data entry.pubkey epoch ∨
        ∃ vote ∈ entry.signedAttestations, vote.targetEpoch = epoch := by
    simp [TargetAt, or_and_right, exists_or]
  -- The limits held before the entry, with none for a key not seen.
  obtain ⟨held, isHeld⟩ : ∃ held, found.getD (none, none) = held := ⟨_, rfl⟩
  obtain ⟨heldSlot, heldEpochs⟩ := held
  have noSlot : heldSlot = none → ∀ slot, ¬SlotAt data entry.pubkey slot := by
    rintro rfl slot seen
    cases found with
    | none =>
      obtain ⟨other, member, named, -⟩ := seen
      exact exact.absent rfl other member named
    | some value =>
      rw [Option.getD_some] at isHeld
      subst isHeld
      exact exact.noSlot _ rfl slot seen
  have someSlot : ∀ limit, heldSlot = some limit → SlotAt data entry.pubkey limit ∧
      ∀ slot, SlotAt data entry.pubkey slot → slot ≤ limit := by
    rintro limit rfl
    cases found with
    | none => simp at isHeld
    | some value =>
      rw [Option.getD_some] at isHeld
      subst isHeld
      exact exact.slot _ _ rfl
  have noEpochs : heldEpochs = none → (∀ epoch, ¬SourceAt data entry.pubkey epoch) ∧
      ∀ epoch, ¬TargetAt data entry.pubkey epoch := by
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
      (SourceAt data entry.pubkey source ∧
        ∀ epoch, SourceAt data entry.pubkey epoch → epoch ≤ source) ∧
      TargetAt data entry.pubkey target ∧
        ∀ epoch, TargetAt data entry.pubkey epoch → epoch ≤ target := by
    rintro source target rfl
    cases found with
    | none => simp at isHeld
    | some value =>
      rw [Option.getD_some] at isHeld
      subst isHeld
      exact exact.epochs _ _ _ rfl
  rw [isHeld]
  obtain ⟨slotEmpty, slotFull⟩ := slots_fold entry.signedBlocks heldSlot
  obtain ⟨epochEmpty, epochFull⟩ := epochs_fold entry.signedAttestations heldEpochs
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
private theorem exact_limits (record : Interchange) (key : BLSPubkey) :
    Exact record.data key record.limits[key]? := by
  -- The entries read so far, with the limits found for them.
  have steps : ∀ (rest read : List InterchangeEntry)
      (found : Std.TreeMap BLSPubkey (Option Slot × Option (Epoch × Epoch))),
      (∀ key : BLSPubkey, Exact read key found[key]?) →
      ∀ key : BLSPubkey, Exact (read ++ rest) key (rest.foldl (init := found) fun limits entry =>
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
        exact (exact _).own
      · rename_i apart
        exact (exact key).other fun same => apart (by rw [same]; exact Std.ReflCmp.compare_self)
  have start : ∀ key : BLSPubkey, Exact [] key
      (∅ : Std.TreeMap BLSPubkey (Option Slot × Option (Epoch × Epoch)))[key]? := by
    intro key
    rw [Std.TreeMap.getElem?_emptyc]
    constructor <;> simp
  have done := steps record.data [] ∅ start key
  rw [List.nil_append] at done
  exact done

/-- Two lists of entries where each covers the messages of the other, key by key. -/
private structure Covers (left right : List InterchangeEntry) : Prop where
  named : ∀ entry ∈ left, ∃ other ∈ right, other.pubkey = entry.pubkey
  slot : ∀ key slot, SlotAt left key slot → ∃ other, SlotAt right key other ∧ slot ≤ other
  source : ∀ key epoch, SourceAt left key epoch →
    ∃ other, SourceAt right key other ∧ epoch ≤ other
  target : ∀ key epoch, TargetAt left key epoch →
    ∃ other, TargetAt right key other ∧ epoch ≤ other

/-- Exact limits of two lists that cover each other agree. -/
private theorem Exact.unique {left right : List InterchangeEntry} {key : BLSPubkey}
    {found1 found2 : Option (Option Slot × Option (Epoch × Epoch))}
    (exact1 : Exact left key found1) (exact2 : Exact right key found2)
    (there : Covers left right) (back : Covers right left) : found1 = found2 := by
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
  rw [lists]
  cases left
  cases right
  simp_all

/-- Records of one chain that cover each other have one compact form. -/
private theorem toMinimal_of_covers {left right : Interchange}
    (root : left.genesisValidatorsRoot = right.genesisValidatorsRoot)
    (there : Covers left.data right.data) (back : Covers right.data left.data) :
    left.toMinimal = right.toMinimal :=
  toMinimal_congr root fun key =>
    (exact_limits left key).unique (exact_limits right key) there back

/-- An entry of a compact record holds the limits of its key. -/
private theorem mem_toMinimal {record : Interchange} {entry : InterchangeEntry} :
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
    simp_all

/-- A compact record covers the record, and is covered by it. -/
private theorem covers_toMinimal (record : Interchange) :
    Covers record.toMinimal.data record.data ∧ Covers record.data record.toMinimal.data := by
  have exact := exact_limits record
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
private theorem Covers.append {left right : List InterchangeEntry} (covers : Covers left right)
    (more : List InterchangeEntry) : Covers (left ++ more) (right ++ more) := by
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
private theorem Covers.of_subset {left right : List InterchangeEntry}
    (inside : ∀ entry ∈ left, entry ∈ right) : Covers left right :=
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
  toMinimal_of_covers rfl ((covers_toMinimal record).1.append more)
    ((covers_toMinimal record).2.append more)

/-- A sequence of imports is one import of all the entries. -/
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

/-- A list of pairs with distinct keys holds one pair of a key at most. -/
private theorem filter_key {β : Type} (key : BLSPubkey) (pairs : List (BLSPubkey × β))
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
private theorem toMinimal_reads (record : Interchange) (key : BLSPubkey) :
    -- The blocks of the key are its single slot limit, if any.
    record.toMinimal.blocksOf key =
        ((record.limits[key]?.getD (none, none)).1.toList.map fun slot =>
          { slot := slot, signingRoot := none }) ∧
      -- The votes of the key are its single epoch-limit pair, if any.
      record.toMinimal.attestationsOf key =
        ((record.limits[key]?.getD (none, none)).2.toList.map fun pair =>
          { sourceEpoch := pair.1, targetEpoch := pair.2, signingRoot := none }) := by
  obtain ⟨found, missing⟩ := filter_key key _ record.limits.distinct_keys_toList
  unfold Interchange.blocksOf Interchange.attestationsOf Interchange.toMinimal
  simp only [List.filter_map]
  cases value : record.limits[key]? with
  | none =>
    have empty := missing fun other member => by
      rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, value] at member
      cases member
    constructor <;> erw [empty] <;> rfl
  | some limits =>
    have one := found limits (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr value)
    constructor <;> erw [one] <;> simp

/-- The answer to a block when the record holds one limit. -/
private theorem checkBlock_limit (limit slot : Slot) (root : Root) :
    checkBlockSigning [{ slot := limit, signingRoot := none }] slot root =
      if limit = slot then .error (.slashableBlock slot)
      else if limit < slot then .ok () else .error (.blockSlotTooLow slot limit) := by
  by_cases same : limit = slot
  · simp [checkBlockSigning, SignedBlockRecord.conflictsWith, same, ensure, bind, Except.bind]
  · by_cases after : limit < slot <;>
    simp [checkBlockSigning, SignedBlockRecord.conflictsWith, same, ensure, bind, Except.bind,
      checkBlockSlot, minBlockSlot, isRepeatBlock, after]

/-- The answer to a vote when the record holds one pair of limits. -/
private theorem checkAttestation_limit (limitS limitT source target : Epoch) (root : Root) :
    -- The check returns the exact outcome determined by the single source and target limit.
    checkAttestationSigning
        [{ sourceEpoch := limitS, targetEpoch := limitT, signingRoot := none }]
        source target root =
      if limitT = target ∨ (source < limitS ∧ limitT < target) ∨
          (limitS < source ∧ target < limitT) then .error (.slashableAttestation source target)
      else if limitS ≤ source then
        if limitT < target then .ok () else .error (.targetEpochTooLow target limitT)
      else .error (.sourceEpochTooLow source limitS) := by
  by_cases broken : limitT = target ∨ (source < limitS ∧ limitT < target) ∨
      (limitS < source ∧ target < limitT)
  · rw [ite_eq_left broken]
    have hit : (⟨limitS, limitT, none⟩ : SignedAttestationRecord).isSlashableWith source target
        root = true := by
      simpa [SignedAttestationRecord.isSlashableWith, or_assoc] using broken
    simp [checkAttestationSigning, hit, ensure, bind, Except.bind]
  · rw [ite_eq_right broken]
    have miss : (⟨limitS, limitT, none⟩ : SignedAttestationRecord).isSlashableWith source target
        root = false := by
      rw [Bool.eq_false_iff]
      intro hit
      exact broken (by simpa [SignedAttestationRecord.isSlashableWith, or_assoc] using hit)
    by_cases reaches : limitS ≤ source <;> by_cases after : limitT < target <;>
    simp [checkAttestationSigning, miss, ensure, bind, Except.bind, checkSourceEpoch,
      checkTargetEpoch, minSourceEpoch, minTargetEpoch, isRepeatAttestation, reaches, after]

/-- Slot limits that answer every block alike are equal. -/
private theorem slots_of_answers {slots1 slots2 : Option Slot} (root : Root)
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
      simp [empty, checkBlock_limit] at this
  | some limit1 =>
    cases slots2 with
    | none =>
      have := same limit1
      simp [empty, checkBlock_limit] at this
    | some limit2 =>
      have := same limit1
      simp only [Option.toList_some, List.map_cons, List.map_nil, checkBlock_limit] at this
      by_cases equal : limit2 = limit1
      · rw [equal]
      · by_cases after : limit2 < limit1 <;> simp [equal, after] at this

/-- With one target limit, limits that answer every vote alike have no later source. -/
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
  rw [checkAttestation_limit, checkAttestation_limit] at answer
  have notAbove : ¬sourceB < sourceA := UInt64.not_lt.mpr (UInt64.le_of_lt below)
  have notReach : ¬sourceB ≤ sourceA := UInt64.not_le.mpr below
  have self : ¬sourceA < sourceA := UInt64.lt_irrefl _
  by_cases after : target < epoch <;>
    simp [apart, below, notAbove, notReach, self, after] at answer

/-- Epoch limits that answer every vote alike are equal. -/
private theorem epochs_of_answers {epochs1 epochs2 : Option (Epoch × Epoch)} (root : Root)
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
      simp [empty, checkAttestation_limit] at this
  | some limit1 =>
    cases epochs2 with
    | none =>
      have := same limit1.1 limit1.2
      simp [empty, checkAttestation_limit] at this
    | some limit2 =>
      obtain ⟨source1, target1⟩ := limit1
      obtain ⟨source2, target2⟩ := limit2
      simp only [Option.toList_some, List.map_cons, List.map_nil] at same
      have targets : target1 = target2 := by
        apply Classical.byContradiction
        intro apart
        have answer := same source1 target2
        rw [checkAttestation_limit, checkAttestation_limit] at answer
        have self : ¬source1 < source1 := UInt64.lt_irrefl _
        by_cases after : target1 < target2 <;>
          simp [apart, self, after] at answer
      subst targets
      have notBelow := source_not_lt root same
      have notAbove := source_not_lt root fun source epoch => (same source epoch).symm
      rw [UInt64.le_antisymm (UInt64.not_lt.mp notAbove) (UInt64.not_lt.mp notBelow)]

/-- A record names a key exactly when its one pass finds limits for it. -/
private theorem namesKey_eq (record : Interchange) (key : BLSPubkey) :
    record.namesKey key = record.limits[key]?.isSome := by
  have exact := exact_limits record key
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
  obtain ⟨there, back⟩ := covers_toMinimal record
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

/-- Signers on one chain that see the same entries hold the same record after importing. -/
theorem foldl_importFile_eq
    -- The starting records and imported files of the two signers.
    {held1 held2 : Interchange} {files1 files2 : List Interchange}
    -- Both signers import at least one file.
    (nonempty1 : files1 ≠ []) (nonempty2 : files2 ≠ [])
    -- Both starting records belong to the same chain.
    (chain : held1.genesisValidatorsRoot = held2.genesisValidatorsRoot)
    -- Both signers hold and import the same set of entries.
    (entries : ∀ entry, entry ∈ held1.data ++ files1.flatMap (·.data) ↔
      entry ∈ held2.data ++ files2.flatMap (·.data)) :
    -- Both signers arrive at the same record.
    files1.foldl Interchange.importFile held1 = files2.foldl Interchange.importFile held2 := by
  rw [foldl_importFile nonempty1, foldl_importFile nonempty2]
  exact toMinimal_of_covers chain (.of_subset fun entry => (entries entry).mp)
    (.of_subset fun entry => (entries entry).mpr)

/-- Two compact records are equal exactly when they agree on chain, keys and signing answers. -/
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
    rw [namesKey_eq, namesKey_eq] at sameName
    have slots : (left.limits[key]?.getD (none, none)).1 =
        (right.limits[key]?.getD (none, none)).1 := by
      refine slots_of_answers left.genesisValidatorsRoot fun slot => ?_
      have answer := blocks key slot left.genesisValidatorsRoot
      unfold Interchange.checkBlock at answer
      rw [(toMinimal_reads left key).1, (toMinimal_reads right key).1] at answer
      exact answer
    have epochs : (left.limits[key]?.getD (none, none)).2 =
        (right.limits[key]?.getD (none, none)).2 := by
      refine epochs_of_answers left.genesisValidatorsRoot fun source target => ?_
      have answer := votes key source target left.genesisValidatorsRoot
      unfold Interchange.checkAttestation at answer
      rw [(toMinimal_reads left key).2, (toMinimal_reads right key).2] at answer
      exact answer
    cases found1 : left.limits[key]? <;> cases found2 : right.limits[key]? <;>
      simp_all [Prod.ext_iff]

end EthLib.Consensus.Interchange
