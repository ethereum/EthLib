module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.History.Era
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Serialization.Proofs.E2store
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the indices and the name of an era file

In an accepted file, the indices of each group find its state and each of its blocks.

So a reader can go straight to any block or state through the indices.

EthLib's reading of empty slots agrees with the SlotIndex text wherever the text reads a block.

A file name joins the configuration, the lowest era, and a short root of the highest era.
-/

@[expose] public section

namespace EthLib.Consensus.History

open EthLib.Base
open EthLib.Serialization

/-- Two errors with one code come from one constructor. -/
theorem EraError.code_injective (e₁ e₂ : EraError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EraError.code

/-- The loop after some groups ends with those groups in front of the groups it reads alone. -/
theorem groupsOf_go : (rs : List Located) → (groups : Array (Nat × List Located)) →
    groupsOf.go rs groups = groups.toList ++ groupsOf rs
  | [], groups => by simp [groupsOf, groupsOf.go]
  | first :: rest, groups => by
    rw [groupsOf, groupsOf.go, groupsOf.go, groupsOf_go _ (groups.push _),
      groupsOf_go _ (#[].push _)]
    simp
termination_by rs => rs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

/-- No records have no groups. -/
@[simp] theorem groupsOf_nil : groupsOf [] = [] := by
  simp [groupsOf, groupsOf.go]

/-- The first record starts a group at its position, which runs until the next Version record. -/
theorem groupsOf_cons (first : Located) (rest : List Located) :
    groupsOf (first :: rest) =
      (first.1, rest.takeWhile (·.2.type != E2store.VERSION)) ::
        groupsOf (rest.dropWhile (·.2.type != E2store.VERSION)) := by
  rw [groupsOf, groupsOf.go, groupsOf_go]
  simp

/-- Each record of a group is a record of the file. -/
private theorem mem_of_mem_groupsOf {records : List Located} {versionAt : Nat}
    {g : List Located} (hg : (versionAt, g) ∈ groupsOf records) {x : Located} (hx : x ∈ g) :
    x ∈ records := by
  -- The loop keeps each group it has, and each group it adds is a run of records it reads.
  suffices ∀ (rs : List Located) (groups : Array (Nat × List Located)),
      (versionAt, g) ∈ groupsOf.go rs groups → (versionAt, g) ∈ groups.toList ∨ x ∈ rs by
    simpa using this records #[] hg
  intro rs groups hm
  fun_induction groupsOf.go rs groups with
  | case1 => exact .inl hm
  | case2 groups pos first rest ih =>
    rcases ih hm with hm | hm
    · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | heq
      · exact .inl hm
      · cases heq
        exact .inr (List.mem_cons_of_mem _ ((List.takeWhile_prefix _).subset hx))
    · exact .inr (List.mem_cons_of_mem _ ((List.dropWhile_suffix _).subset hm))

/-- The first record of what the loop over Version records skips to is a Version record. -/
private theorem version_head_dropWhile (rs : List Located) :
    ∀ r ∈ (rs.dropWhile (·.2.type != E2store.VERSION)).head?, r.2.type = E2store.VERSION := by
  induction rs with
  | nil => simp
  | cons first rest ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih
    · rename_i hne
      intro r hr
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
      subst hr
      simpa using hne

/-- Each group follows a Version record at its position, when the records start with one.

The records of the group come right after it, and none of them is a Version record. -/
theorem split_of_mem_groupsOf {records : List Located} {versionAt : Nat}
    {g : List Located} (hhead : ∀ r ∈ records.head?, r.2.type = E2store.VERSION)
    (hg : (versionAt, g) ∈ groupsOf records) :
    ∃ (pre post : List Located) (r : E2store.Record),
      records = pre ++ (versionAt, r) :: g ++ post ∧ r.type = E2store.VERSION ∧
      ∀ x ∈ g, x.2.type ≠ E2store.VERSION := by
  -- The loop starts each group at the head of what it has left, which is a Version record.
  suffices ∀ (rs : List Located) (groups : Array (Nat × List Located)),
      (∀ r ∈ rs.head?, r.2.type = E2store.VERSION) →
      (versionAt, g) ∈ groupsOf.go rs groups →
      (versionAt, g) ∈ groups.toList ∨ ∃ (pre post : List Located) (r : E2store.Record),
        rs = pre ++ (versionAt, r) :: g ++ post ∧ r.type = E2store.VERSION ∧
        ∀ x ∈ g, x.2.type ≠ E2store.VERSION by
    simpa using this records #[] hhead hg
  intro rs groups hh hm
  fun_induction groupsOf.go rs groups with
  | case1 => exact .inl hm
  | case2 groups pos first rest ih =>
    have hsplit := List.takeWhile_append_dropWhile (p := (·.2.type != E2store.VERSION)) (l := rest)
    rcases ih (version_head_dropWhile rest) hm with hm | ⟨pre, post, r, heq, ht, hnot⟩
    · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | heq
      · exact .inl hm
      · cases heq
        refine .inr ⟨[], rest.dropWhile (·.2.type != E2store.VERSION), first, ?_, hh _ rfl, ?_⟩
        · simp [hsplit]
        · intro x hx
          simpa using List.all_eq_true.mp List.all_takeWhile _ hx
    · refine .inr ⟨(pos, first) :: rest.takeWhile (·.2.type != E2store.VERSION) ++ pre, post, r,
        ?_, ht, hnot⟩
      conv => lhs; rw [← hsplit, heq]
      simp

/-- The records of a decoded file start with a Version record. -/
theorem version_head_of_decodeFile {bytes : ByteArray} {records : List E2store.Record}
    (decoded : E2store.decodeFile bytes = .ok records) :
    ∀ r ∈ ((E2store.recordStarts 0 records).zip records).head?, r.2.type = E2store.VERSION := by
  obtain ⟨-, first, -⟩ := E2store.decodeFile_eq_ok_iff.mp decoded
  cases records with
  | nil => simp
  | cons head rest =>
    rw [E2store.recordStarts_cons]
    intro r hr
    simp only [List.zip_cons_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hr
    subst hr
    simpa using first

/-- In a decoded file, each record of a group starts after the Version record of the group. -/
theorem lt_of_mem_groupsOf {bytes : ByteArray} {records : List E2store.Record}
    (decoded : E2store.decodeFile bytes = .ok records) {versionAt : Nat} {g : List Located}
    (hg : (versionAt, g) ∈ groupsOf ((E2store.recordStarts 0 records).zip records))
    {x : Located} (hx : x ∈ g) : versionAt < x.1 := by
  obtain ⟨pre, post, r, split, -, -⟩ :=
    split_of_mem_groupsOf (version_head_of_decodeFile decoded) hg
  exact E2store.lt_of_recordStarts_zip (by rw [split, List.append_assoc, List.cons_append])
    (List.mem_append_left _ hx)

/-- The indices that split off are records of the group, and SlotIndex records. -/
private theorem splitIndices_spec {records : List Located} {others : List Located}
    {blockIndexAt : Option Located} {stateIndexAt : Located}
    (h : splitIndices records = some (others, blockIndexAt, stateIndexAt)) :
    stateIndexAt ∈ records ∧ stateIndexAt.2.type = SLOT_INDEX ∧
      ∀ b, blockIndexAt = some b → b ∈ records ∧ b.2.type = SLOT_INDEX := by
  have hm : ∀ x, x ∈ records.reverse → x ∈ records := fun x => List.mem_reverse.mp
  unfold splitIndices at h
  split at h <;> rename_i heq
  · split at h
    · cases h
    split at h
    · cases h
      exact ⟨hm _ (heq ▸ List.mem_cons_self), by simp_all, fun b hb => by
        cases hb
        exact ⟨hm _ (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self), by assumption⟩⟩
    · cases h
      exact ⟨hm _ (heq ▸ List.mem_cons_self), by simp_all, fun b hb => by cases hb⟩
  · split at h
    · cases h
    · cases h
      exact ⟨hm _ (heq ▸ List.mem_cons_self), by simp_all, fun b hb => by cases hb⟩
  · cases h

/-- Each slot that an index gives a block has an entry of a block, and points where it says. -/
private theorem mem_indexedSlots {versionAt indexAt : Nat} {index : E2store.Index} {slot : Nat}
    {pos : Int} (h : (slot, pos) ∈ indexedSlots versionAt indexAt index) :
    ∃ (i : Nat) (hi : i < index.offsets.length), ¬IsEmptyOffset versionAt indexAt index.offsets[i] ∧
      slot = index.startingNumber + i ∧ pos = indexAt + index.offsets[i] := by
  obtain ⟨⟨offset, i⟩, hm, he⟩ := List.mem_filterMap.mp h
  rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hm
  obtain ⟨hi, hoff⟩ := hm
  dsimp only at he
  split at he
  · cases he
  · cases he
    exact ⟨i, hi, hoff ▸ by assumption, rfl, by rw [hoff]⟩

/-- Each entry of a block in an index gives its slot a block, at the position it points at. -/
private theorem mem_indexedSlots_of_not_isEmptyOffset {versionAt indexAt : Nat}
    {index : E2store.Index} {i : Nat}
    (hi : i < index.offsets.length) (hne : ¬IsEmptyOffset versionAt indexAt index.offsets[i]) :
    (index.startingNumber + i, (indexAt : Int) + index.offsets[i]) ∈
      indexedSlots versionAt indexAt index := by
  refine List.mem_filterMap.mpr ⟨(index.offsets[i], i), ?_, ?_⟩
  · rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]
  · simp [hne]

/-- The matched blocks keep the slots of the index, in order. -/
private theorem matchBlocks_map_fst {slots : List (Nat × Int)} {records : List Located}
    {out : List (Nat × E2store.Record)} (h : matchBlocks slots records = .ok out) :
    out.map Prod.fst = slots.map Prod.fst := by
  induction slots generalizing records out with
  | nil =>
    cases records with
    | nil => cases h; rfl
    | cons r rs => cases h
  | cons s ss ih =>
    obtain ⟨slot, pos⟩ := s
    cases records with
    | nil => cases h
    | cons r rs =>
      obtain ⟨start, record⟩ := r
      rw [matchBlocks] at h
      split at h
      · cases hrest : matchBlocks ss rs with
        | error e => rw [hrest] at h; cases h
        | ok rest =>
          rw [hrest] at h
          cases h
          simp [ih hrest]
      · cases h

/-- A passed check of the slots without a block finds one root for such a slot and the one before.

It holds for each such slot but the first of the index. -/
private theorem checkEmptySlots_root {fork : Fork} {preset : Preset}
    {state : BeaconState preset fork} {versionAt indexAt : Nat} {index : E2store.Index}
    (h : checkEmptySlots state versionAt indexAt index = .ok ()) {i : Nat}
    (hlt : i < index.offsets.length) (hz : IsEmptyOffset versionAt indexAt index.offsets[i])
    (h0 : i ≠ 0) :
    ∃ root, getBlockRootAtSlot state (UInt64.ofNat (index.startingNumber + i - 1)) = .ok root ∧
      getBlockRootAtSlot state (UInt64.ofNat (index.startingNumber + i)) = .ok root := by
  unfold checkEmptySlots at h
  have hstep := forM_ok_iff.mp h (index.offsets[i], i) (by
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlt])
  dsimp only at hstep
  rw [ite_eq_left ⟨hz, h0⟩] at hstep
  rcases hb : getBlockRootAtSlot state (UInt64.ofNat (index.startingNumber + i - 1)) with e | before
  · simp only [hb, Except.mapError, bind, Except.bind] at hstep
    cases hstep
  rcases hr : getBlockRootAtSlot state (UInt64.ofNat (index.startingNumber + i)) with e | root
  · simp only [hb, hr, Except.mapError, bind, Except.bind] at hstep
    cases hstep
  simp only [hb, hr, Except.mapError, bind, Except.bind] at hstep
  split at hstep
  · rename_i hsame
    exact ⟨root, hsame ▸ rfl, rfl⟩
  · cases hstep

/-- Each matched block comes from a slot of the index and a record at the position it points at. -/
private theorem matchBlocks_mem {slots : List (Nat × Int)} {records : List Located}
    {out : List (Nat × E2store.Record)} (h : matchBlocks slots records = .ok out)
    {p : Nat × E2store.Record} (hp : p ∈ out) :
    ∃ start : Nat, (p.1, (start : Int)) ∈ slots ∧ (start, p.2) ∈ records := by
  induction slots generalizing records out with
  | nil =>
    cases records with
    | nil => cases h; simp at hp
    | cons r rs => cases h
  | cons s ss ih =>
    obtain ⟨slot, pos⟩ := s
    cases records with
    | nil => cases h
    | cons r rs =>
      obtain ⟨start, record⟩ := r
      rw [matchBlocks] at h
      split at h
      · rename_i hpos
        cases hrest : matchBlocks ss rs with
        | error e => rw [hrest] at h; cases h
        | ok rest =>
          rw [hrest] at h
          cases h
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨start, hpos ▸ List.mem_cons_self, List.mem_cons_self⟩
          · obtain ⟨st, h1, h2⟩ := ih hrest hp
            exact ⟨st, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
      · cases h

/-- A block that reads from its record decodes from it, at the fork of its slot, and checks out. -/
private theorem readBlock_facts {preset : Preset} {config : Config} {fork : Fork}
    -- The state `state`, slot `slot` and record `record`.
    {state : BeaconState preset fork} {slot : Nat} {record : E2store.Record}
    -- The block `block` reads from the record at that slot, checked against the state.
    {block : EraBlock preset} (h : readBlock preset config state slot record = .ok block) :
    -- The data of the record decompresses to some bytes `ssz`.
    ∃ ssz, Networking.Snappy.decodeFrames record.data = .ok ssz ∧
      -- The fork of the block is the fork of the slot.
      block.fork = forkAtSlot preset config slot ∧
      -- The bytes decode, at that fork, to the signed block.
      Ssz.SszType.deserialize (SignedBeaconBlock preset block.fork) ssz = .ok block.block ∧
      -- The slot of the block is the slot of its message.
      block.slot = block.block.message.slot ∧
      -- As a number, that slot is `slot`.
      block.slot.toNat = slot ∧
      -- The root of the block is the root of its message.
      Ssz.SszType.hashTreeRoot block.block.message = .ok block.root ∧
      -- The state holds that root for the slot of the block.
      getBlockRootAtSlot state block.slot = .ok block.root := by
  unfold readBlock at h
  cases hd : Networking.Snappy.decodeFrames record.data with
  | error e => simp [hd, bind, Except.bind, Except.mapError] at h
  | ok ssz =>
  cases hs : Ssz.SszType.deserialize
      (SignedBeaconBlock preset (forkAtSlot preset config slot)) ssz with
  | error e => simp [hd, hs, bind, Except.bind, Except.mapError] at h
  | ok b =>
  cases hr : Ssz.SszType.hashTreeRoot b.message with
  | error e =>
    simp [hd, hs, hr, bind, Except.bind, Except.mapError, throw, throwThe,
      MonadExceptOf.throw] at h
    split at h <;> cases h
  | ok root =>
  cases hg : getBlockRootAtSlot state b.message.slot with
  | error e =>
    simp [hd, hs, hr, hg, bind, Except.bind, Except.mapError, throw, throwThe,
      MonadExceptOf.throw] at h
    split at h <;> cases h
  | ok expected =>
  simp [hd, hs, hr, hg, bind, Except.bind, Except.mapError, throw, throwThe,
    MonadExceptOf.throw, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
      rename_i h1 h2
      exact ⟨ssz, rfl, rfl, hs, rfl, h1, hr, h2 ▸ hg⟩
    · cases h
  · cases h

/-- What the blocks of an accepted group after era 0 passed, through its index of blocks. -/
private structure BlocksRead (preset : Preset) (config : Config) (g : List Located)
    (group : EraGroup preset) (blockIndexAt : Located) (blockIndex : E2store.Index)
    (slots : List (Nat × E2store.Record)) : Prop where
  mem : blockIndexAt ∈ g
  type : blockIndexAt.2.type = SLOT_INDEX
  found : group.blockIndex = some (blockIndexAt.1, blockIndex)
  read : E2store.readIndex blockIndexAt.2.data = .ok blockIndex
  range : blockIndex.startingNumber + preset.SLOTS_PER_HISTORICAL_ROOT.toNat =
    group.stateIndex.2.startingNumber
  length : blockIndex.offsets.length = preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  matched : matchBlocks (indexedSlots group.versionAt blockIndexAt.1 blockIndex)
    (g.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)) = .ok slots
  blocks : slots.mapM (fun p => readBlock preset config group.state p.1 p.2) = .ok group.blocks
  empty : checkEmptySlots group.state group.versionAt blockIndexAt.1 blockIndex = .ok ()

/-- What an accepted group passed on its way: its state, its indices and its blocks. -/
private theorem readGroup_facts {preset : Preset} {config : Config} {versionAt : Nat}
    -- The located records `g` and group `group`.
    {g : List Located} {group : EraGroup preset}
    -- The records read to the group, after the Version record at `versionAt`.
    (h : readGroup preset config versionAt g = .ok group) :
    -- The records hold a state record and the index of the state.
    (∃ (stateAt stateIndexAt : Located) (ssz : ByteArray),
      -- The state record is among the records.
      stateAt ∈ g ∧
      -- It has the type of a compressed state.
      stateAt.2.type = COMPRESSED_BEACON_STATE ∧
      -- The record of the index of the state is among the records.
      stateIndexAt ∈ g ∧
      -- It has the SlotIndex type.
      stateIndexAt.2.type = SLOT_INDEX ∧
      -- The group keeps the position of that index record.
      group.stateIndex.1 = stateIndexAt.1 ∧
      -- The data of the index record reads to the index of the state that the group keeps.
      E2store.readIndex stateIndexAt.2.data = .ok group.stateIndex.2 ∧
      -- The index has one offset, and that offset points from the index record at the state record.
      group.stateIndex.2.offsets.map ((stateIndexAt.1 : Int) + ·) = [(stateAt.1 : Int)] ∧
      -- The data of the state record decompresses to some bytes `ssz`.
      Networking.Snappy.decodeFrames stateAt.2.data = .ok ssz ∧
      -- The bytes decode, at the fork of the group, to the state of the group.
      Ssz.SszType.deserialize (BeaconState preset group.fork) ssz = .ok group.state ∧
      -- The fork of the group is the fork of the first slot of the index of the state.
      group.fork = forkAtSlot preset config group.stateIndex.2.startingNumber ∧
      -- The state is at that slot.
      group.state.slot.toNat = group.stateIndex.2.startingNumber ∧
      -- That slot is a multiple of the length of the buffer of block roots.
      group.stateIndex.2.startingNumber % preset.SLOTS_PER_HISTORICAL_ROOT.toNat = 0 ∧
      -- The era is that slot over that length.
      group.era = group.stateIndex.2.startingNumber / preset.SLOTS_PER_HISTORICAL_ROOT.toNat) ∧
    -- Either the era of the group is 0.
    (group.era = 0 ∧
      -- In that case the group has no block.
      group.blocks = [] ∧
      -- In that case the group has no index of blocks.
      group.blockIndex = none ∨
      -- Or the era of the group is not 0.
      group.era ≠ 0 ∧
      -- In that case the blocks read through an index of blocks among the records.
      ∃ (blockIndexAt : Located) (blockIndex : E2store.Index)
        (slots : List (Nat × E2store.Record)),
        BlocksRead preset config g group blockIndexAt blockIndex slots) ∧
    -- The group keeps the position of its Version record.
    group.versionAt = versionAt := by
  unfold readGroup at h
  dsimp only at h
  split at h
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i stateAt tail hdrop
  have hstate : stateAt ∈ g :=
    (List.dropWhile_suffix _).subset (hdrop ▸ List.mem_cons_self)
  have htail : ∀ x ∈ tail, x ∈ g := fun x hx =>
    (List.dropWhile_suffix _).subset (hdrop ▸ List.mem_cons_of_mem _ hx)
  by_cases htype : stateAt.2.type = COMPRESSED_BEACON_STATE
  rotate_left
  · simp [htype, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rcases hsplit : splitIndices tail with _ | ⟨others, blockIndexAt, stateIndexAt⟩
  · simp [htype, hsplit, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨hsi, hsitype, hbi⟩ := splitIndices_spec hsplit
  rcases hidx : E2store.readIndex stateIndexAt.2.data with e | stateIndex
  · simp [htype, hsplit, hidx, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      Except.mapError] at h
    split at h <;> cases h
  simp [htype, hsplit, hidx, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      Except.mapError] at h
  split at h
  · cases h
  by_cases hoff : stateIndex.offsets.map ((stateIndexAt.1 : Int) + ·) = [(stateAt.1 : Int)]
  rotate_left
  · rw [ite_eq_right hoff] at h; cases h
  rw [ite_eq_left hoff] at h
  rcases hd : Networking.Snappy.decodeFrames stateAt.2.data with e | ssz
  · simp [hd] at h
  simp only [hd] at h
  rcases hs : Ssz.SszType.deserialize
      (BeaconState preset (forkAtSlot preset config stateIndex.startingNumber)) ssz with e | state
  · simp [hs] at h
  simp only [hs] at h
  by_cases hslot : state.slot.toNat = stateIndex.startingNumber ∧
      stateIndex.startingNumber % preset.SLOTS_PER_HISTORICAL_ROOT.toNat = 0
  rotate_left
  · rw [ite_eq_right hslot] at h; cases h
  rw [ite_eq_left hslot] at h
  split at h
  rotate_left
  · cases h
  by_cases hera : preset.SLOTS_PER_HISTORICAL_ROOT.toNat = 0 ∨
      stateIndex.startingNumber < preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  · rw [ite_eq_left hera] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨⟨stateAt, stateIndexAt, ssz, hstate, htype, htail _ hsi, hsitype, rfl, hidx, hoff,
        hd, hs, rfl, hslot.1, hslot.2, (Nat.div_eq_zero_iff.mpr hera).symm⟩,
        Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
    · cases h
  rw [ite_eq_right hera] at h
  rcases blockIndexAt with _ | bi
  · cases h
  obtain ⟨hbim, hbit⟩ := hbi bi rfl
  rcases hbidx : E2store.readIndex bi.2.data with e | blockIndex
  · simp [hbidx] at h
  simp only [hbidx] at h
  split at h
  rotate_left
  · cases h
  rename_i hrange
  rcases hm : matchBlocks (indexedSlots versionAt bi.1 blockIndex)
      (g.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)) with e | slots
  · simp [hm] at h
  simp only [hm] at h
  rcases hb : slots.mapM (fun p => readBlock preset config state p.1 p.2) with e | blocks
  · simp [hb] at h
  simp only [hb] at h
  split at h
  · cases h
  · rename_i hempty
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨⟨stateAt, stateIndexAt, ssz, hstate, htype, htail _ hsi, hsitype, rfl, hidx, hoff, hd,
      hs, rfl, hslot.1, hslot.2, rfl⟩,
      Or.inr ⟨fun h0 => hera (Nat.div_eq_zero_iff.mp h0), bi, blockIndex, slots,
        ⟨htail _ hbim, hbit, rfl, hbidx, hrange.1, hrange.2, hm, hb, hempty⟩⟩, rfl⟩

/-- Each group of an accepted file reads from a group of the records of the decoded bytes. -/
private theorem decodeEra_group {preset : Preset} {config : Config} {bytes : ByteArray}
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    {group : EraGroup preset} (hg : group ∈ groups) :
    ∃ (records : List E2store.Record) (versionAt : Nat) (g : List Located),
      E2store.decode bytes = .ok records ∧
      (versionAt, g) ∈ groupsOf ((E2store.recordStarts 0 records).zip records) ∧
      readGroup preset config versionAt g = .ok group := by
  unfold decodeEra at h
  rcases hf : E2store.decodeFile bytes with e | records
  · simp [hf, Except.mapError, bind, Except.bind] at h
  simp only [hf, Except.mapError, bind, Except.bind] at h
  obtain ⟨⟨versionAt, g⟩, hgm, hrg⟩ := mapM_ok_mem h group hg
  exact ⟨records, versionAt, g, (E2store.decodeFile_eq_ok_iff.mp hf).1, hgm, hrg⟩

/-- Each group of an accepted file reads from the records after a Version record of the file. -/
private theorem decodeEra_split {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to the groups `groups`.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group `group` is one of them.
    {group : EraGroup preset} (hg : group ∈ groups) :
    -- Some records, a position `versionAt`, the records `pre`, `g`, `post` and a record `r`.
    ∃ (records : List E2store.Record) (versionAt : Nat) (pre g post : List Located)
      (r : E2store.Record),
      -- The file decodes to the records.
      E2store.decode bytes = .ok records ∧
      -- The located records are `pre`, then `r` at `versionAt`, then `g`, then `post`.
      (E2store.recordStarts 0 records).zip records = pre ++ (versionAt, r) :: g ++ post ∧
      -- The record `r` is a Version record.
      r.type = E2store.VERSION ∧
      -- The record `r` has no data.
      r.data.size = 0 ∧
      -- No record of `g` is a Version record.
      (∀ x ∈ g, x.2.type ≠ E2store.VERSION) ∧
      -- The records `g` read to the group, after the Version record at `versionAt`.
      readGroup preset config versionAt g = .ok group := by
  unfold decodeEra at h
  rcases hf : E2store.decodeFile bytes with e | records
  · simp [hf, Except.mapError, bind, Except.bind] at h
  simp only [hf, Except.mapError, bind, Except.bind] at h
  obtain ⟨⟨versionAt, g⟩, hgm, hrg⟩ := mapM_ok_mem h group hg
  obtain ⟨hdec, -, hsize⟩ := E2store.decodeFile_eq_ok_iff.mp hf
  -- The file starts with a Version record, so each group starts at one.
  obtain ⟨pre, post, r, hsplit, htype, hnot⟩ :=
    split_of_mem_groupsOf (version_head_of_decodeFile hf) hgm
  have hmem : (versionAt, r) ∈ (E2store.recordStarts 0 records).zip records := by
    rw [hsplit]
    simp
  exact ⟨records, versionAt, pre, g, post, r, hdec, hsplit, htype,
    hsize r (List.of_mem_zip hmem).2 htype, hnot, hrg⟩

/-- In an accepted file, there is a Version record at the position that each group gives. -/
theorem decodeEra_versionAt {preset : Preset} {config : Config} {bytes : ByteArray}
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    {group : EraGroup preset} (hg : group ∈ groups) :
    E2store.readHeader bytes group.versionAt = .ok { type := E2store.VERSION, length := 0 } := by
  obtain ⟨records, versionAt, pre, g, post, r, hdec, hsplit, htype, hsize, -, hrg⟩ :=
    decodeEra_split h hg
  have hmem : (versionAt, r) ∈ (E2store.recordStarts 0 records).zip records := by
    rw [hsplit]
    simp
  rw [(readGroup_facts hrg).2.2, (E2store.record_at_mem hdec hmem).1, htype, hsize]

/-- In an accepted file, a SlotIndex record sits at the position of the index of blocks of a group.

Its data reads as that index. -/
theorem decodeEra_blockIndexAt {preset : Preset} {config : Config} {bytes : ByteArray}
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group is one of them.
    {group : EraGroup preset} (hg : group ∈ groups) {indexAt : Nat} {index : E2store.Index}
    (hi : group.blockIndex = some (indexAt, index)) :
    ∃ length, E2store.readHeader bytes indexAt = .ok { type := SLOT_INDEX, length } ∧
      E2store.readIndex (bytes.extract (indexAt + 8) (indexAt + 8 + length)) = .ok index := by
  obtain ⟨records, _, g, hdec, hgm, hrg⟩ := decodeEra_group h hg
  rcases (readGroup_facts hrg).2.1 with ⟨-, -, hnone⟩ | ⟨-, bi, blockIndex, slots, hread⟩
  · rw [hnone] at hi
    cases hi
  have same := hread.found.symm.trans hi
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨header, data⟩ := E2store.record_at_mem hdec (mem_of_mem_groupsOf hgm hread.mem)
  exact ⟨_, by rw [header, hread.type], by rw [data, hread.read]⟩

/-- In an accepted file, the indices of each group follow the Version record at its position. -/
theorem decodeEra_groupRecords {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to the groups `groups`.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group `group` is one of them.
    {group : EraGroup preset} (hg : group ∈ groups) :
    -- Some records, the records `pre`, `g` and `post`, and a record `version`.
    ∃ (records : List E2store.Record) (pre g post : List Located) (version : E2store.Record),
      -- The file decodes to the records.
      E2store.decode bytes = .ok records ∧
      -- The located records are `pre`, `version` at the position the group keeps, `g`, `post`.
      (E2store.recordStarts 0 records).zip records =
        pre ++ (group.versionAt, version) :: g ++ post ∧
      -- The record `version` is a Version record.
      version.type = E2store.VERSION ∧
      -- No other Version record comes in `g`.
      (∀ x ∈ g, x.2.type ≠ E2store.VERSION) ∧
      -- The index of the state sits at the position of a record of `g`.
      group.stateIndex.1 ∈ g.map (·.1) ∧
      -- The index of blocks, if the group has one, sits at the position of a record of `g`.
      ∀ indexAt index, group.blockIndex = some (indexAt, index) → indexAt ∈ g.map (·.1) := by
  obtain ⟨records, versionAt, pre, g, post, r, hdec, hsplit, htype, -, hnot, hrg⟩ :=
    decodeEra_split h hg
  have hat := (readGroup_facts hrg).2.2
  obtain ⟨_, stateIndexAt, _, -, -, hsi, -, hsat, -⟩ := (readGroup_facts hrg).1
  refine ⟨records, pre, g, post, r, hdec, by rw [hat]; exact hsplit, htype, hnot,
    by rw [hsat]; exact List.mem_map.mpr ⟨_, hsi, rfl⟩, ?_⟩
  intro indexAt index hi
  rcases (readGroup_facts hrg).2.1 with ⟨-, -, hnone⟩ | ⟨-, bi, blockIndex, slots, hread⟩
  · rw [hnone] at hi
    cases hi
  · rw [hread.found] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.1]
    exact List.mem_map.mpr ⟨_, hread.mem, rfl⟩

/-- A group of an accepted file with an index of blocks read its blocks through that index. -/
private theorem decodeEra_blocksRead {preset : Preset} {config : Config} {bytes : ByteArray}
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    {group : EraGroup preset} (hg : group ∈ groups) {indexAt : Nat} {index : E2store.Index}
    (hi : group.blockIndex = some (indexAt, index)) :
    ∃ (g : List Located) (blockIndexAt : Located) (slots : List (Nat × E2store.Record)),
      blockIndexAt.1 = indexAt ∧ BlocksRead preset config g group blockIndexAt index slots := by
  obtain ⟨-, _, g, -, -, hrg⟩ := decodeEra_group h hg
  rcases (readGroup_facts hrg).2.1 with ⟨-, -, hnone⟩ | ⟨-, bi, blockIndex, slots, hread⟩
  · rw [hnone] at hi
    cases hi
  have hsame := hread.found.symm.trans hi
  simp only [Option.some.injEq, Prod.mk.injEq] at hsame
  obtain ⟨hat, rfl⟩ := hsame
  exact ⟨g, bi, slots, hat, hread⟩

/-- Each block of a group of an accepted file reads from a block record that the index points at. -/
private theorem decodeEra_block_facts {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to the groups `groups`.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group `group` is one of them.
    {group : EraGroup preset} (hg : group ∈ groups)
    -- The block `block` is one of the blocks of that group.
    {block : EraBlock preset} (hb : block ∈ group.blocks) :
    -- Some records, a position `indexAt`, an index, a slot, a position `start` and a record.
    ∃ (records : List E2store.Record) (indexAt : Nat) (index : E2store.Index) (slot : Nat)
      (start : Nat) (record : E2store.Record),
      -- The file decodes to the records.
      E2store.decode bytes = .ok records ∧
      -- The group has the index of blocks `index`, at the position `indexAt`.
      group.blockIndex = some (indexAt, index) ∧
      -- The index gives the slot a block record at the position `start`.
      (slot, (start : Int)) ∈ indexedSlots group.versionAt indexAt index ∧
      -- The record sits at `start` in the file.
      (start, record) ∈ (E2store.recordStarts 0 records).zip records ∧
      -- The record is a block record.
      record.type = COMPRESSED_SIGNED_BEACON_BLOCK ∧
      -- The block reads from the record at the slot, checked against the state of the group.
      readBlock preset config group.state slot record = .ok block := by
  obtain ⟨records, _, g, hdec, hgm, hrg⟩ := decodeEra_group h hg
  rcases (readGroup_facts hrg).2.1 with ⟨-, hnil, -⟩ | ⟨-, bi, blockIndex, slots, hread⟩
  · rw [hnil] at hb
    cases hb
  obtain ⟨⟨slot, record⟩, hsm, hrb⟩ := mapM_ok_mem hread.blocks block hb
  obtain ⟨start, hsl, hrec⟩ := matchBlocks_mem hread.matched hsm
  exact ⟨records, bi.1, blockIndex, slot, start, record, hdec, hread.found, hsl,
    mem_of_mem_groupsOf hgm ((List.takeWhile_prefix _).subset hrec),
    by simpa using List.all_eq_true.mp List.all_takeWhile _ hrec, hrb⟩

/-- In an accepted file, the index of the state of each group finds the state. -/
theorem decodeEra_state {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to the groups `groups`.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group `group` is one of them.
    {group : EraGroup preset} (hg : group ∈ groups) :
    -- The index record of the state sits at the position the group keeps.
    (∃ length,
      -- A header of an index record of `length` bytes sits at that position.
      E2store.readHeader bytes group.stateIndex.1 = .ok { type := SLOT_INDEX, length } ∧
      -- The body of that record reads as the index of the state the group keeps.
      E2store.readIndex (bytes.extract (group.stateIndex.1 + 8) (group.stateIndex.1 + 8 + length)) =
        .ok group.stateIndex.2) ∧
    -- Some entry `offset`, position `pos`, length `length` and bytes `ssz`.
    ∃ (offset : Int) (pos length : Nat) (ssz : ByteArray),
      -- The index of the state has the single entry `offset`.
      group.stateIndex.2.offsets = [offset] ∧
      -- The position `pos` is the position of the index record plus `offset`.
      (pos : Int) = group.stateIndex.1 + offset ∧
      -- A header of a compressed state record of `length` bytes sits at `pos`.
      E2store.readHeader bytes pos = .ok { type := COMPRESSED_BEACON_STATE, length } ∧
      -- The body of that record decompresses to `ssz`.
      Networking.Snappy.decodeFrames (bytes.extract (pos + 8) (pos + 8 + length)) = .ok ssz ∧
      -- The bytes `ssz` decode, at the fork of the group, to the state of the group.
      Ssz.SszType.deserialize (BeaconState preset group.fork) ssz = .ok group.state ∧
      -- The fork of the group is the fork at the first slot of the index.
      group.fork = forkAtSlot preset config group.stateIndex.2.startingNumber ∧
      -- The state is at the first slot of the index.
      group.state.slot.toNat = group.stateIndex.2.startingNumber ∧
      -- The era of the group ends at the first slot of the index.
    group.era * preset.SLOTS_PER_HISTORICAL_ROOT.toNat = group.stateIndex.2.startingNumber := by
  obtain ⟨records, _, g, hdec, hgm, hrg⟩ := decodeEra_group h hg
  obtain ⟨stateAt, stateIndexAt, ssz, hstate, htype, hsi, hsitype, hpos, hidx, hoff, hd, hs, hfork,
    hslot, hmod, hera⟩ := (readGroup_facts hrg).1
  have hat := fun x (hx : x ∈ g) =>
    E2store.record_at_mem hdec (mem_of_mem_groupsOf hgm hx)
  obtain ⟨hsh, hsx⟩ := hat _ hsi
  obtain ⟨hh, hx⟩ := hat _ hstate
  obtain ⟨offset, hone, hoffset⟩ := List.map_eq_singleton_iff.mp hoff
  refine ⟨⟨stateIndexAt.2.data.size, ?_, ?_⟩, offset, stateAt.1, stateAt.2.data.size, ssz, hone,
    ?_, ?_, ?_, hs, hfork, hslot, ?_⟩
  · rw [hpos, hsh, hsitype]
  · rw [hpos, hsx, hidx]
  · rw [hpos, ← hoffset]
  · rw [hh, htype]
  · rw [hx, hd]
  · rw [hera, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]

/-- In an accepted file, the index of blocks finds each block of a group. -/
theorem decodeEra_block {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to the groups `groups`.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group `group` is one of them.
    {group : EraGroup preset} (hg : group ∈ groups)
    -- The block `block` is one of the blocks of that group.
    {block : EraBlock preset} (hb : block ∈ group.blocks) :
    -- The group has an index of blocks `index`, at the position `indexAt`.
    ∃ (indexAt : Nat) (index : E2store.Index), group.blockIndex = some (indexAt, index) ∧
      -- A SlotIndex header sits at `indexAt` in the file.
      (∃ length, E2store.readHeader bytes indexAt = .ok { type := SLOT_INDEX, length } ∧
        -- The data after that header reads to `index`.
        E2store.readIndex (bytes.extract (indexAt + 8) (indexAt + 8 + length)) = .ok index) ∧
      -- The entry `i` is for the slot of the block, the first slot of the index plus `i`.
      ∃ (i : Nat) (hi : i < index.offsets.length), index.startingNumber + i = block.slot.toNat ∧
        -- That entry marks no empty slot.
        ¬IsEmptyOffset group.versionAt indexAt index.offsets[i] ∧
        -- The entry points from the index record at a position `pos`.
        ∃ (pos length : Nat) (ssz : ByteArray), (pos : Int) = indexAt + index.offsets[i] ∧
          -- A block record header sits at `pos`.
          E2store.readHeader bytes pos = .ok { type := COMPRESSED_SIGNED_BEACON_BLOCK, length } ∧
          -- The data after that header decompresses to some bytes `ssz`.
          Networking.Snappy.decodeFrames (bytes.extract (pos + 8) (pos + 8 + length)) = .ok ssz ∧
          -- The bytes decode, at the fork of the block, to the block.
          Ssz.SszType.deserialize (SignedBeaconBlock preset block.fork) ssz = .ok block.block := by
  obtain ⟨records, indexAt, index, slot, start, record, hdec, hbig, hsl, hrec, hrt, hrb⟩ :=
    decodeEra_block_facts h hg hb
  obtain ⟨i, hi, hne, hslot, hstart⟩ := mem_indexedSlots hsl
  obtain ⟨ssz, hd, -, hs, -, hbs, -, -⟩ := readBlock_facts hrb
  obtain ⟨hh, hx⟩ := E2store.record_at_mem hdec hrec
  refine ⟨indexAt, index, hbig, decodeEra_blockIndexAt h hg hbig, i, hi, ?_, hne, start,
    record.data.size, ssz, hstart, ?_, ?_, hs⟩
  · rw [hbs, hslot]
  · rw [hh, hrt]
  · rw [hx, hd]

/-- In an accepted file, each block of a group has the root that the state holds for its slot. -/
theorem decodeEra_blockRoot {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to the groups `groups`.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group `group` is one of them.
    {group : EraGroup preset} (hg : group ∈ groups)
    -- The block `block` is one of the blocks of that group.
    {block : EraBlock preset} (hb : block ∈ group.blocks) :
    -- The block has the slot of its message.
    block.slot = block.block.message.slot ∧
      -- The block has the fork of that slot.
      block.fork = forkAtSlot preset config block.slot.toNat ∧
      -- The root of the block is the root of its message.
      Ssz.SszType.hashTreeRoot block.block.message = .ok block.root ∧
      -- The state of the group holds that root for the slot of the block.
      getBlockRootAtSlot group.state block.slot = .ok block.root := by
  obtain ⟨_, _, _, slot, _, _, -, -, -, -, -, hrb⟩ := decodeEra_block_facts h hg hb
  obtain ⟨-, -, hfork, -, hms, hbs, hroot, hget⟩ := readBlock_facts hrb
  exact ⟨hms, hbs ▸ hfork, hroot, hget⟩

/-- In an accepted file, a group of era 0 has no block, and a later group has a full index. -/
theorem decodeEra_blockIndex {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to the groups `groups`.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group `group` is one of them.
    {group : EraGroup preset} (hg : group ∈ groups) :
    -- A group of era 0 has no block.
    (group.era = 0 → group.blocks = [] ∧
      -- A group of era 0 has no index of blocks.
      group.blockIndex = none) ∧
      -- A group of a later era has an index of blocks `index`, at the position `indexAt`.
      (group.era ≠ 0 → ∃ (indexAt : Nat) (index : E2store.Index),
        group.blockIndex = some (indexAt, index) ∧
        -- The first slot of the index is one era of slots before the slot of the state.
        index.startingNumber + preset.SLOTS_PER_HISTORICAL_ROOT.toNat =
          group.stateIndex.2.startingNumber ∧
        -- The index has one entry per slot of the era.
        index.offsets.length = preset.SLOTS_PER_HISTORICAL_ROOT.toNat) := by
  obtain ⟨-, _, g, -, -, hrg⟩ := decodeEra_group h hg
  rcases (readGroup_facts hrg).2.1 with ⟨h0, hnil, hnone⟩ | ⟨hne, bi, blockIndex, slots, hread⟩
  · exact ⟨fun _ => ⟨hnil, hnone⟩, fun hne => absurd h0 hne⟩
  · exact ⟨fun h0 => absurd h0 hne,
      fun _ => ⟨bi.1, blockIndex, hread.found, hread.range, hread.length⟩⟩

/-- In an accepted file, each entry of an index of blocks but those of empty slots has its block.

The group holds a block at the slot of the entry.

The index finds that block, as the theorem on the blocks of a group says.

So a reader that follows an entry that marks no empty slot lands on a block of the group. -/
theorem decodeEra_entry {preset : Preset} {config : Config} {bytes : ByteArray}
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    {group : EraGroup preset} (hg : group ∈ groups) {indexAt : Nat} {index : E2store.Index}
    (hi : group.blockIndex = some (indexAt, index)) (i : Nat) (hlt : i < index.offsets.length)
    (hne : ¬IsEmptyOffset group.versionAt indexAt index.offsets[i]) :
    ∃ block ∈ group.blocks, block.slot.toNat = index.startingNumber + i := by
  obtain ⟨g, bi, slots, rfl, hread⟩ := decodeEra_blocksRead h hg hi
  have hslots := matchBlocks_map_fst hread.matched
  have hblocks : group.blocks.map (·.slot.toNat) = slots.map Prod.fst :=
    map_of_mapM_ok (fun _ _ hrb => by
      obtain ⟨-, -, -, -, -, hslot, -⟩ := readBlock_facts hrb
      exact hslot) hread.blocks
  have hmem : index.startingNumber + i ∈ group.blocks.map (·.slot.toNat) := by
    rw [hblocks, hslots]
    exact List.mem_map_of_mem (f := Prod.fst) (mem_indexedSlots_of_not_isEmptyOffset hlt hne)
  obtain ⟨block, hb, hslot⟩ := List.mem_map.mp hmem
  exact ⟨block, hb, hslot⟩

/-- In an accepted file, each slot that the index of blocks marks empty repeats a root.

It holds for each such slot but the first slot of the era.

The state holds the same block root for its slot as for the slot before. -/
theorem decodeEra_emptySlot {preset : Preset} {config : Config} {bytes : ByteArray}
    {groups : List (EraGroup preset)}
    -- The file decodes to `groups`.
    (h : decodeEra preset config bytes = .ok groups)
    {group : EraGroup preset} (hg : group ∈ groups) {indexAt : Nat} {index : E2store.Index}
    -- The group has an index of blocks, `index`, at offset `indexAt`.
    (hi : group.blockIndex = some (indexAt, index))
    -- Entry `i` of the index exists.
    (i : Nat) (hlt : i < index.offsets.length)
    -- Entry `i` marks its slot empty.
    (hz : IsEmptyOffset group.versionAt indexAt index.offsets[i])
    -- Entry `i` is not the first entry, the first slot of the era.
    (h0 : i ≠ 0) :
    -- Some block root `root` is that of both slots.
    ∃ root,
      -- The slot before has the block root `root`.
      getBlockRootAtSlot group.state (UInt64.ofNat (index.startingNumber + i - 1)) = .ok root ∧
      -- The empty slot has the same block root.
      getBlockRootAtSlot group.state (UInt64.ofNat (index.startingNumber + i)) = .ok root := by
  obtain ⟨_, _, _, rfl, hread⟩ := decodeEra_blocksRead h hg hi
  exact checkEmptySlots_root hread.empty hlt hz h0

/-- The slots and block roots that make the boundary check pass for an empty first slot. -/
theorem checkEraBoundary_empty_iff {preset : Preset} {previous current : EraGroup preset}
    -- The later group has its block index at `indexAt`.
    {indexAt : Nat} {index : E2store.Index} (hi : current.blockIndex = some (indexAt, index))
    -- The index has an entry for the first slot.
    (hlt : 0 < index.offsets.length)
    -- That entry marks the slot empty.
    (hz : IsEmptyOffset current.versionAt indexAt index.offsets[0]) :
    -- The boundary passes exactly under these conditions.
    checkEraBoundary previous current = true ↔
      -- The eras are consecutive and the first slot has a predecessor.
      previous.era + 1 = current.era ∧ index.startingNumber ≠ 0 ∧
      -- The earlier state is at the start of the later index.
      previous.state.slot.toNat = index.startingNumber ∧
      -- The last slot of the preceding era and the first of this one share a root.
      ∃ root, getBlockRootAtSlot previous.state (UInt64.ofNat (index.startingNumber - 1)) =
          .ok root ∧
        -- The later state holds that root at the empty slot.
        getBlockRootAtSlot current.state (UInt64.ofNat index.startingNumber) = .ok root := by
  simp only [checkEraBoundary, hi, List.getElem?_eq_getElem hlt, ite_eq_left hz]
  cases getBlockRootAtSlot previous.state (UInt64.ofNat (index.startingNumber - 1)) <;>
    cases getBlockRootAtSlot current.state (UInt64.ofNat index.startingNumber) <;>
    simp [and_assoc]
  intro _ _ _
  exact eq_comm

/-- With a checked boundary, every empty slot in the decoded group repeats the previous root. -/
theorem decodeEra_emptySlot_of_boundary {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to these groups.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The later group is in the file.
    {previous group : EraGroup preset} (hg : group ∈ groups)
    -- The caller checked it against the preceding group.
    (boundary : checkEraBoundary previous group = true)
    -- The later group has this block index.
    {indexAt : Nat} {index : E2store.Index} (hi : group.blockIndex = some (indexAt, index))
    -- The index has an entry at position `i`.
    (i : Nat) (hlt : i < index.offsets.length)
    -- That entry marks an empty slot.
    (hz : IsEmptyOffset group.versionAt indexAt index.offsets[i]) :
    -- Both slots have the same block root.
    ∃ root,
      -- At the boundary the preceding slot belongs to the earlier state.
      (if i = 0 then getBlockRootAtSlot previous.state (UInt64.ofNat (index.startingNumber - 1))
       else getBlockRootAtSlot group.state (UInt64.ofNat (index.startingNumber + i - 1))) =
        .ok root ∧
      -- The later state always holds the root of the empty slot.
      getBlockRootAtSlot group.state (UInt64.ofNat (index.startingNumber + i)) = .ok root := by
  by_cases first : i = 0
  · subst i
    simp only [ite_true, Nat.add_zero]
    exact ((checkEraBoundary_empty_iff hi hlt hz).mp boundary).2.2.2
  · simp only [ite_eq_right first]
    exact decodeEra_emptySlot h hg hi i hlt hz first

/-! ## The SlotIndex reading of offsets -/

/-- Whether an offset marks a slot without a block, as the SlotIndex text reads it. -/
abbrev IsEmptyOffsetText (offset : Int) : Prop :=
  -- SlotIndex: an offset of 0 indicates that no data is present for the given slot.
  offset = 0

/-- EthLib reads an offset as the text does, unless it points at the Version record. -/
theorem isEmptyOffset_iff_text {versionAt indexAt : Nat} {offset : Int}
    -- Assume the offset, if it is not 0, points elsewhere than the Version record.
    (apart : offset ≠ 0 → (indexAt : Int) + offset ≠ versionAt) :
    IsEmptyOffset versionAt indexAt offset ↔ IsEmptyOffsetText offset := by
  by_cases zero : offset = 0
  · simp [IsEmptyOffset, zero]
  · simp [IsEmptyOffset, zero, apart zero]

/-- The slots that the text gives a block in an index at `indexAt`, with where each points.

They are those that EthLib gives, with the Version record taken at the index itself. -/
def textIndexedSlots (indexAt : Nat) (index : E2store.Index) : List (Nat × Int) :=
  -- At the index itself, no offset other than 0 reaches the Version record.
  --
  -- So EthLib's test is then that of the text, an offset of 0.
  indexedSlots indexAt indexAt index

/-- Unless an offset other than 0 points at the Version record, EthLib reads the text's slots. -/
private theorem indexedSlots_eq_filterMap {versionAt indexAt : Nat} {index : E2store.Index}
    -- Assume each offset other than 0 points elsewhere than the Version record.
    (apart : ∀ offset ∈ index.offsets, offset ≠ 0 → (indexAt : Int) + offset ≠ versionAt) :
    indexedSlots versionAt indexAt index = index.offsets.zipIdx.filterMap fun (offset, i) =>
      if IsEmptyOffsetText offset then none
      else some (index.startingNumber + i, (indexAt : Int) + offset) := by
  unfold indexedSlots
  refine filterMap_congr fun ⟨offset, i⟩ member => ?_
  rw [List.mk_mem_zipIdx_iff_getElem?] at member
  simp only [isEmptyOffset_iff_text (apart offset (List.mem_of_getElem? member))]

/-- The text gives each entry whose offset is not 0 a block, where the offset points.

The offset counts bytes from the beginning of the index record. -/
theorem textIndexedSlots_eq (indexAt : Nat) (index : E2store.Index) :
    textIndexedSlots indexAt index = index.offsets.zipIdx.filterMap fun (offset, i) =>
      if IsEmptyOffsetText offset then none
      else some (index.startingNumber + i, (indexAt : Int) + offset) :=
  indexedSlots_eq_filterMap fun _ _ _ => by omega

/-- EthLib gives the slots of an index the blocks that the text gives them.

That holds unless an offset other than 0 points at the Version record. -/
theorem indexedSlots_eq_textIndexedSlots {versionAt indexAt : Nat} {index : E2store.Index}
    -- Assume each offset other than 0 points elsewhere than the Version record.
    (apart : ∀ offset ∈ index.offsets, offset ≠ 0 → (indexAt : Int) + offset ≠ versionAt) :
    indexedSlots versionAt indexAt index = textIndexedSlots indexAt index := by
  rw [textIndexedSlots_eq]
  exact indexedSlots_eq_filterMap apart

/-- Two loops over a list agree when their bodies agree on each of its elements. -/
private theorem forM_congr {m : Type → Type} [Monad m] {α : Type} {l : List α}
    {f g : α → m PUnit} (h : ∀ a ∈ l, f a = g a) : l.forM f = l.forM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (do f a; l.forM f) = (do g a; l.forM g)
    rw [h a List.mem_cons_self, ih fun b mem => h b (List.mem_cons_of_mem _ mem)]

/-- EthLib checks the empty slots of an index as the text reads them.

That holds unless an offset other than 0 points at the Version record. -/
theorem checkEmptySlots_eq_text {fork : Fork} {preset : Preset} (state : BeaconState preset fork)
    {versionAt indexAt : Nat} {index : E2store.Index}
    -- Assume each offset other than 0 points elsewhere than the Version record.
    (apart : ∀ offset ∈ index.offsets, offset ≠ 0 → (indexAt : Int) + offset ≠ versionAt) :
    -- With the Version record taken at the index itself, the test is that of the text.
    checkEmptySlots state versionAt indexAt index =
      checkEmptySlots state indexAt indexAt index := by
  unfold checkEmptySlots
  refine forM_congr fun ⟨offset, i⟩ member => ?_
  rw [List.mk_mem_zipIdx_iff_getElem?] at member
  simp only [isEmptyOffset_iff_text (apart offset (List.mem_of_getElem? member)),
    isEmptyOffset_iff_text (versionAt := indexAt) (indexAt := indexAt) (offset := offset)
      fun _ => by omega]

/-- Each slot that block records match points at the start of one of them. -/
private theorem matchBlocks_start {slots : List (Nat × Int)} {records : List Located}
    {out : List (Nat × E2store.Record)} (h : matchBlocks slots records = .ok out)
    {slot : Nat × Int} (member : slot ∈ slots) : ∃ record ∈ records, slot.2 = record.1 := by
  induction slots generalizing records out with
  | nil => cases member
  | cons s ss ih =>
    obtain ⟨_, pos⟩ := s
    cases records with
    | nil => cases h
    | cons r rs =>
      obtain ⟨start, record⟩ := r
      rw [matchBlocks] at h
      split at h
      · rename_i here
        cases rest : matchBlocks ss rs with
        | error e => rw [rest] at h; cases h
        | ok _ =>
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨_, List.mem_cons_self, here⟩
          · obtain ⟨found, inside, starts⟩ := ih rest later
            exact ⟨found, List.mem_cons_of_mem _ inside, starts⟩
      · cases h

/-- Where the text matches the slots of an index with blocks, offsets miss the Version record.

That holds for each offset other than 0.

Assume every block record starts after the Version record. -/
theorem apart_of_matchBlocks_text {versionAt indexAt : Nat} {index : E2store.Index}
    {records : List Located} {out : List (Nat × E2store.Record)}
    (matched : matchBlocks (textIndexedSlots indexAt index) records = .ok out)
    (after : ∀ record ∈ records, versionAt < record.1) :
    ∀ offset ∈ index.offsets, offset ≠ 0 → (indexAt : Int) + offset ≠ versionAt := by
  intro offset inside nonzero pointed
  -- The text gives that entry a block, so a block record starts at the Version record.
  obtain ⟨i, found⟩ := List.getElem?_of_mem inside
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨record, inside, starts⟩ := matchBlocks_start matched
    (mem_indexedSlots_of_not_isEmptyOffset (versionAt := indexAt) lt (by omega))
  have := after record inside
  omega

/-- Where the text matches the slots of an index with block records, EthLib matches the same.

Assume every block record starts after the Version record. -/
theorem matchBlocks_of_text {versionAt indexAt : Nat} {index : E2store.Index}
    {records : List Located} {out : List (Nat × E2store.Record)}
    (matched : matchBlocks (textIndexedSlots indexAt index) records = .ok out)
    (after : ∀ record ∈ records, versionAt < record.1) :
    matchBlocks (indexedSlots versionAt indexAt index) records = .ok out := by
  rw [indexedSlots_eq_textIndexedSlots (apart_of_matchBlocks_text matched after)]
  exact matched

/-- In a decoded file, where the text matches an index with records of a group, so does EthLib. -/
theorem matchBlocks_checkEmptySlots_of_text {bytes : ByteArray} {records : List E2store.Record}
    -- The file decodes to `records`, and `versionAt` and `g` are a position and records.
    (decoded : E2store.decodeFile bytes = .ok records) {versionAt : Nat} {g : List Located}
    -- The records `g`, after the Version record at `versionAt`, are a group of the file.
    (hg : (versionAt, g) ∈ groupsOf ((E2store.recordStarts 0 records).zip records))
    -- The records `blocks` are among those of the group, with a position and an index.
    {blocks : List Located} (sub : blocks ⊆ g) {indexAt : Nat} {index : E2store.Index}
    -- The matches `out`.
    {out : List (Nat × E2store.Record)}
    -- As the text reads the index at `indexAt`, it matches the records `blocks` to slots in `out`.
    (matched : matchBlocks (textIndexedSlots indexAt index) blocks = .ok out) :
    -- EthLib matches the same records to the same slots.
    matchBlocks (indexedSlots versionAt indexAt index) blocks = .ok out ∧
      -- For every state, EthLib checks the empty slots as the text reads them.
      ∀ {fork : Fork} {preset : Preset} (state : BeaconState preset fork),
        checkEmptySlots state versionAt indexAt index =
          checkEmptySlots state indexAt indexAt index := by
  have after : ∀ record ∈ blocks, versionAt < record.1 := fun record inside =>
    lt_of_mem_groupsOf decoded hg (sub inside)
  exact ⟨matchBlocks_of_text matched after,
    fun state => checkEmptySlots_eq_text state (apart_of_matchBlocks_text matched after)⟩

/-- In an accepted file, an entry of an index of blocks for an empty slot points at a header. -/
theorem decodeEra_emptyOffset {preset : Preset} {config : Config} {bytes : ByteArray}
    -- The file decodes to the groups `groups`.
    {groups : List (EraGroup preset)} (h : decodeEra preset config bytes = .ok groups)
    -- The group `group` is one of them, and `indexAt` and `index` are a position and an index.
    {group : EraGroup preset} (hg : group ∈ groups) {indexAt : Nat} {index : E2store.Index}
    -- The group has the index of blocks `index`, at the position `indexAt`.
    (hi : group.blockIndex = some (indexAt, index))
    -- The entry number `i` is below the number of entries of the index.
    (i : Nat) (hlt : i < index.offsets.length)
    -- That entry marks an empty slot.
    (hz : IsEmptyOffset group.versionAt indexAt index.offsets[i]) :
    -- The entry `i` points from the index record at a position `pos`.
    ∃ (pos : Nat) (header : E2store.Header), (indexAt : Int) + index.offsets[i] = pos ∧
      -- A header sits at `pos` in the file.
      E2store.readHeader bytes pos = .ok header ∧
      -- That header has the type of a SlotIndex record or of a Version record.
      (header.type = SLOT_INDEX ∨ header.type = E2store.VERSION) := by
  rcases hz with zero | version
  · -- An offset of 0 points at the index record itself.
    obtain ⟨_, read, -⟩ := decodeEra_blockIndexAt h hg hi
    exact ⟨indexAt, _, by rw [zero, Int.add_zero], read, .inl rfl⟩
  · -- The other form points at the Version record of the group.
    exact ⟨group.versionAt, _, version, decodeEra_versionAt h hg, .inr rfl⟩

/-! ## The name of a file -/

/-- The root that a state gives for an era is one of three roots, and only these. -/
theorem eraRoot_eq_ok_iff {preset : Preset} {fork : Fork} {state : BeaconState preset fork}
    -- The era `era` and root `root`.
    {era : Nat} {root : Root} :
    -- The state gives the root for the era exactly when one of three cases holds.
    eraRoot state era = .ok root ↔
      -- Either the era is 0.
      (era = 0 ∧
        -- In that case the root is the genesis validators root.
        root = state.genesisValidatorsRoot) ∨
      -- Or the era is `n + 1`.
      (∃ n, era = n + 1 ∧
        -- In that case the root is the historical root at index `n`.
        state.historicalRoots.data[n]? = some root) ∨
      -- Or the era is `n + 1`.
      (∃ n, era = n + 1 ∧
        -- In that case `n` is past the historical roots.
        state.historicalRoots.data.size ≤ n ∧
        -- The state is from Capella on, with a summary at `n` less the count of historical roots.
        ∃ (capella : .shapella ≤ fork) (summary : HistoricalSummary),
          (state.historicalSummaries capella).data[n - state.historicalRoots.data.size]? =
            some summary ∧
          -- The root is the root of that summary.
          Ssz.SszType.hashTreeRoot summary = .ok root) := by
  cases era with
  | zero => simp [eraRoot, pure, Except.pure, eq_comm]
  | succ n =>
    simp only [eraRoot, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases hr : n < state.historicalRoots.data.size
    · simp only [hr, dite_true, pure, Except.pure]
      simp [hr]
      omega
    · simp only [hr, dite_false]
      by_cases capella : .shapella ≤ fork
      · simp only [capella, dite_true]
        by_cases hs :
            n - state.historicalRoots.data.size < (state.historicalSummaries capella).data.size
        · obtain ⟨r, hroot⟩ := Ssz.SszType.hashTreeRoot_total
            (Ssz.SszType.sized_of_countsBounded (by decide)
              (state.historicalSummaries capella).data[n - state.historicalRoots.data.size])
          simp [hs, hroot, hr, Except.mapError]
          omega
        · simp [hs, hr, throw, throwThe, MonadExceptOf.throw]
      · simp [capella, hr, throw, throwThe, MonadExceptOf.throw]

/-- The root of an era fails exactly when the state holds no root for it.

The error then carries the era, since hashing a summary never fails.

So era 0 never fails, and neither does an era within the historical roots.

A later era fails before Capella, and from Capella when it is past the summaries too. -/
theorem eraRoot_eq_error_iff {preset : Preset} {fork : Fork} {state : BeaconState preset fork}
    {era : Nat} {e : EraError} :
    eraRoot state era = .error e ↔
      e = .eraRoot era ∧ state.historicalRoots.data.size < era ∧
        ∀ capella : .shapella ≤ fork,
          state.historicalRoots.data.size + (state.historicalSummaries capella).data.size <
            era := by
  cases era with
  | zero => simp [eraRoot, pure, Except.pure]
  | succ n =>
    simp only [eraRoot, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases hr : n < state.historicalRoots.data.size
    · simp only [hr, dite_true, pure, Except.pure]
      simp
      omega
    · simp only [hr, dite_false]
      by_cases capella : .shapella ≤ fork
      · simp only [capella, dite_true]
        by_cases hs :
            n - state.historicalRoots.data.size < (state.historicalSummaries capella).data.size
        · obtain ⟨r, hroot⟩ := Ssz.SszType.hashTreeRoot_total
            (Ssz.SszType.sized_of_countsBounded (by decide)
              (state.historicalSummaries capella).data[n - state.historicalRoots.data.size])
          simp [hs, hroot, Except.mapError]
          omega
        · simp only [hs, dite_false, throw, throwThe, MonadExceptOf.throw, Except.error.injEq]
          exact ⟨fun h => ⟨h.symm, by omega, fun _ => by omega⟩, fun h => h.1.symm⟩
      · simp only [capella, dite_false, throw, throwThe, MonadExceptOf.throw, Except.error.injEq]
        exact ⟨fun h => ⟨h.symm, by omega, fun c => c.elim⟩, fun h => h.1.symm⟩

/-- Let a number fit in `k` decimal places.

Its decimal digits, after zeros up to `k` places, are its digits by place. -/
private theorem leftpad_toDigits (n k : Nat) (hk : (Nat.toDigits 10 n).length ≤ k) :
    (Nat.toDigits 10 n).leftpad k '0' =
      List.ofFn fun i : Fin k => Nat.digitChar (n / 10 ^ (k - 1 - i) % 10) := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
      have := Nat.length_toDigits_pos (b := 10) (n := n); omega⟩
    rw [List.ofFn_succ_last]
    by_cases hn : n < 10
    · rw [Nat.toDigits_of_lt_base hn]
      have hlast : n / 10 ^ (m + 1 - 1 - m) % 10 = n := by simp [Nat.mod_eq_of_lt hn]
      simp only [List.leftpad, List.length_singleton, Fin.val_last, hlast]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.length_replicate] at h1
      have hdiv : n / 10 ^ (m - j) = 0 := by
        apply Nat.div_eq_of_lt
        calc n < 10 := hn
          _ = 10 ^ 1 := by simp
          _ ≤ 10 ^ (m - j) := Nat.pow_le_pow_right (by decide) (by omega)
      simp [hdiv]
    · rw [Nat.toDigits_of_base_le (by decide) (by omega)] at hk ⊢
      simp only [List.length_append, List.length_singleton] at hk
      have hpad : (Nat.toDigits 10 (n / 10) ++ [Nat.digitChar (n % 10)]).leftpad (m + 1) '0' =
          (Nat.toDigits 10 (n / 10)).leftpad m '0' ++ [Nat.digitChar (n % 10)] := by
        simp only [List.leftpad, List.length_append, List.length_singleton, List.append_assoc]
        congr 2
        omega
      rw [hpad, ih (n / 10) (by omega) m (by omega)]
      congr 1
      · apply List.ext_getElem (by simp)
        intro j h1 h2
        simp only [List.length_ofFn] at h1
        have hj : n / 10 ^ (m - j) = n / 10 / 10 ^ (m - 1 - j) := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
          congr 2
          omega
        simp [hj]
      · simp

/-- The digits of an era are its decimal digits by place, with zeros in front up to five places.

The last digit is the units.

An era of more than five digits keeps all its digits. -/
theorem eraDigits_toList (era : Nat) :
    (E2store.eraDigits era).toList =
      List.ofFn fun i : Fin (max 5 (Nat.toDigits 10 era).length) =>
        Nat.digitChar (era / 10 ^ (max 5 (Nat.toDigits 10 era).length - 1 - i) % 10) := by
  rw [E2store.eraDigits, String.toList_ofList, ← leftpad_toDigits era _ (Nat.le_max_right _ _)]
  simp only [List.leftpad]
  congr 2
  omega

/-- Below `10 ^ 5`, the digits of an era are its five decimal digits by place. -/
theorem eraDigits_toList_of_lt {era : Nat} (h : era < 10 ^ 5) :
    (E2store.eraDigits era).toList =
      List.ofFn fun i : Fin 5 => Nat.digitChar (era / 10 ^ (4 - i.val) % 10) := by
  have hlen : max 5 (Nat.toDigits 10 era).length = 5 :=
    Nat.max_eq_left ((Nat.length_toDigits_le_iff (by decide) (by decide)).mpr h)
  rw [eraDigits_toList, hlen]

/-- Folding by the higher era, the later on a tie, gives the last group of the highest era. -/
private theorem foldl_highest {preset : Preset} (highest : EraGroup preset) :
    ∀ (top : EraGroup preset) (groups before after : List (EraGroup preset)),
      top :: groups = before ++ highest :: after → (∀ g ∈ before, g.era ≤ highest.era) →
      (∀ g ∈ after, g.era < highest.era) →
      groups.foldl (fun top group => if top.era ≤ group.era then group else top) top = highest := by
  intro top groups
  induction groups generalizing top with
  | nil =>
    intro before after h _ _
    cases before with
    | nil => simp at h; exact h.1
    | cons b bs => simp at h
  | cons g gs ih =>
    intro before after h hbefore hafter
    simp only [List.foldl_cons]
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlt := hafter g (by simp)
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      exact ih top [] gs (by simp) (by simp) (fun x hx => hafter x (by simp [hx]))
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have htop := hbefore top (by simp)
      cases bs with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_left_iff.mpr (fun h => absurd htop h)]
        exact ih g [] gs (by simp) (by simp) hafter
      | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        have hg := hbefore g (by simp)
        apply ih _ (_ :: cs) after (by rw [h]; rfl) _ hafter
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · split <;> assumption
        · exact hbefore x (by simp [hx])

/-- The name of a file of groups is the configuration name, the lowest era and a short root.

The [era format] gives this name, with the first 4 bytes of the root, §File name.

[era format]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era.md?plain=1#L17
-/
theorem eraFileName_eq {preset : Preset} {config : Config} {first : EraGroup preset}
    {rest before after : List (EraGroup preset)} {highest : EraGroup preset} {lowest : Nat}
    -- The groups split at the group `highest`, whose root goes into the name.
    (hsplit : first :: rest = before ++ highest :: after)
    -- No group before `highest` has a higher era.
    (hbefore : ∀ g ∈ before, g.era ≤ highest.era)
    -- Every group after it has a lower era, so `highest` is the last group of the highest era.
    (hafter : ∀ g ∈ after, g.era < highest.era)
    -- Some group has the era `lowest`.
    (hlowest : ∃ g ∈ first :: rest, g.era = lowest)
    -- No group has an era below `lowest`.
    (hle : ∀ g ∈ first :: rest, lowest ≤ g.era) :
    -- The name is built from the era root of `highest`, and fails exactly as that root fails.
    eraFileName config first rest = (eraRoot highest.state highest.era).map fun root =>
      -- The name starts with the configuration name, a dash, the digits of `lowest` and a dash.
      config.CONFIG_NAME ++ "-" ++ E2store.eraDigits lowest ++ "-" ++
        -- The first 4 bytes of the root follow as lowercase hex, and `.era` ends the name.
        String.ofList ((root.toList.take 4).flatMap byteHexDigits) ++ ".era" := by
  have hlow : rest.foldl (fun era group => min era group.era) first.era = lowest := by
    have h : ((first :: rest).map (·.era)).min? = some lowest :=
      List.min?_eq_some_iff.mpr ⟨by simpa [eq_comm] using hlowest, by simpa using hle⟩
    rwa [List.map_cons, List.min?_cons', List.foldl_map, Option.some.injEq] at h
  have hhigh := foldl_highest highest first rest before after hsplit hbefore hafter
  rw [eraFileName]
  simp only [hlow]
  rw [hhigh]
  cases eraRoot highest.state highest.era <;> rfl

end EthLib.Consensus.History
