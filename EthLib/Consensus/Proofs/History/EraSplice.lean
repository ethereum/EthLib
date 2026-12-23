module

public import EthLib.Consensus.Proofs.History.Era

/-!
# Proofs: joining and splitting era files

The [era document][era] says that groups can freely be split and combined.

Joining accepted era files decodes to their groups, with positions moved by the bytes before them.

An accepted era file splits into accepted nonempty pieces exactly at the Version records of groups.

[era]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era.md?plain=1#L52
-/

@[expose] public section

namespace EthLib.Consensus.History

open EthLib.Base EthLib.Consensus EthLib.Serialization
open EthLib.Serialization.E2store (Record Index VERSION)

/-- Move every recorded byte position in a group up by `offset`. -/
def EraGroup.shiftUp {preset : Preset} (offset : Nat) (group : EraGroup preset) : EraGroup preset :=
  { group with
    versionAt := offset + group.versionAt
    blockIndex := group.blockIndex.map (fun i => (offset + i.1, i.2))
    stateIndex := (offset + group.stateIndex.1, group.stateIndex.2) }

/-- Move every recorded byte position in a group down by `offset`, stopping at 0. -/
def EraGroup.shiftDown {preset : Preset} (offset : Nat) (group : EraGroup preset) :
    EraGroup preset :=
  { group with
    versionAt := group.versionAt - offset
    blockIndex := group.blockIndex.map (fun i => (i.1 - offset, i.2))
    stateIndex := (group.stateIndex.1 - offset, group.stateIndex.2) }

/-- Moving the positions of a group down undoes moving them up by the same offset. -/
theorem EraGroup.shiftDown_shiftUp {preset : Preset} (offset : Nat) (group : EraGroup preset) :
    (group.shiftUp offset).shiftDown offset = group := by
  cases group with
  | mk versionAt era blocks fork state others blockIndex stateIndex =>
    cases blockIndex <;> simp [EraGroup.shiftUp, EraGroup.shiftDown]

/-! ### Moving a group keeps how it reads -/

-- A record of a file, at its position moved up by `k`.
private def shiftLocated (k : Nat) (record : Located) : Located := (k + record.1, record.2)

-- A slot of an index, with the position it points at moved up by `k`.
private def shiftTarget (k : Nat) (slot : Nat × Int) : Nat × Int := (slot.1, (k : Int) + slot.2)

-- Both forms of an empty slot stay empty, since the index and the Version record move together.
private theorem isEmptyOffset_shift (k versionAt indexAt : Nat) (offset : Int) :
    IsEmptyOffset (k + versionAt) (k + indexAt) offset ↔
      IsEmptyOffset versionAt indexAt offset := by
  unfold IsEmptyOffset
  omega

private theorem indexedSlots_shift (k versionAt indexAt : Nat) (index : Index) :
    indexedSlots (k + versionAt) (k + indexAt) index =
      (indexedSlots versionAt indexAt index).map (shiftTarget k) := by
  unfold indexedSlots
  rw [List.map_filterMap]
  apply congrArg (fun f => index.offsets.zipIdx.filterMap f)
  funext ⟨offset, i⟩
  simp only [isEmptyOffset_shift]
  split
  · rfl
  · simp only [Option.map_some, shiftTarget, Int.natCast_add, Int.add_assoc]

private theorem checkEmptySlots_shift {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) (k versionAt indexAt : Nat) (index : Index) :
    checkEmptySlots state (k + versionAt) (k + indexAt) index =
      checkEmptySlots state versionAt indexAt index := by
  unfold checkEmptySlots
  congr 1
  funext ⟨offset, i⟩
  simp only [isEmptyOffset_shift]

private theorem stateOffsets_shift_iff (k indexAt stateAt : Nat) (offsets : List Int) :
    offsets.map (fun x => ((k + indexAt : Nat) : Int) + x) = [((k + stateAt : Nat) : Int)] ↔
      offsets.map (fun x => (indexAt : Int) + x) = [(stateAt : Int)] := by
  cases offsets with
  | nil => simp
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      omega
    | cons y ys => simp

private theorem matchBlocks_shift (k : Nat) (slots : List (Nat × Int)) (records : List Located) :
    (matchBlocks (slots.map (shiftTarget k)) (records.map (shiftLocated k))).mapError
        EraError.code =
      (matchBlocks slots records).mapError EraError.code := by
  induction slots generalizing records with
  | nil =>
    cases records with
    | nil => rfl
    | cons r rs => cases r; rfl
  | cons slot slots ih =>
    obtain ⟨slot, pos⟩ := slot
    cases records with
    | nil => rfl
    | cons r rs =>
      obtain ⟨start, r⟩ := r
      have heq : ((k : Int) + pos = (k : Int) + (start : Int)) ↔ (pos = (start : Int)) := by
        omega
      simp only [List.map_cons, shiftTarget, shiftLocated, matchBlocks, Int.natCast_add, heq]
      split
      · specialize ih rs
        cases a : matchBlocks (slots.map (shiftTarget k)) (rs.map (shiftLocated k)) <;>
          cases b : matchBlocks slots rs <;>
          simp only [a, b, Except.mapError, Except.map, Except.ok.injEq, Except.error.injEq,
            reduceCtorEq] at ih ⊢
        · exact ih
        · subst ih; rfl
      · rfl

private theorem splitIndices_shift (k : Nat) (tail : List Located) :
    splitIndices (tail.map (shiftLocated k)) = (splitIndices tail).map fun t =>
      (t.1.map (shiftLocated k), t.2.1.map (shiftLocated k), shiftLocated k t.2.2) := by
  unfold splitIndices
  rw [← List.map_reverse]
  cases tail.reverse with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, shiftLocated]
      split <;> rfl
    | cons y rs =>
      simp only [List.map_cons, shiftLocated]
      split
      · rfl
      · split <;> simp only [Option.map_some, Option.map_none, List.map_reverse,
          List.map_cons, shiftLocated]

private theorem find?_eraType_shift (k : Nat) (records : List Located) :
    (records.map (shiftLocated k)).find? (ERA_TYPES.contains ·.2.type) =
      (records.find? (ERA_TYPES.contains ·.2.type)).map (shiftLocated k) := by
  rw [List.find?_map]
  rfl

private theorem map_snd_shift (k : Nat) (records : List Located) :
    (records.map (shiftLocated k)).map Prod.snd = records.map Prod.snd := by
  rw [List.map_map]
  rfl

private theorem takeWhile_isBlock_shift (k : Nat) (records : List Located) :
    (records.map (shiftLocated k)).takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK) =
      (records.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)).map (shiftLocated k) := by
  rw [List.takeWhile_map]
  rfl

private theorem dropWhile_isBlock_shift (k : Nat) (records : List Located) :
    (records.map (shiftLocated k)).dropWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK) =
      (records.dropWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)).map (shiftLocated k) := by
  rw [List.dropWhile_map]
  rfl

-- A read moved up by `k` has the error code of the original, or its group moved up by `k`.
--
-- An accepted original group also starts at `versionAt`.
private def ShiftedResult {preset : Preset} (k versionAt : Nat)
    (moved original : Except EraError (EraGroup preset)) : Prop :=
  moved.mapError EraError.code = (original.map (EraGroup.shiftUp k)).mapError EraError.code ∧
    ∀ group, original = .ok group → group.versionAt = versionAt

private theorem shiftedResult_error {preset : Preset} {k versionAt : Nat} {a b : EraError}
    (h : a.code = b.code) : ShiftedResult (preset := preset) k versionAt (.error a) (.error b) :=
  ⟨congrArg (Except.error (α := EraGroup preset)) h, fun _ he => nomatch he⟩

private theorem shiftedResult_ok {preset : Preset} {k versionAt : Nat} {a b : EraGroup preset}
    (h : a = b.shiftUp k) (hv : b.versionAt = versionAt) :
    ShiftedResult k versionAt (.ok a) (.ok b) := by
  subst a
  exact ⟨rfl, fun _ e => (Except.ok.inj e) ▸ hv⟩

-- Reading the records of a group, all moved up by `k`, gives the same group moved up by `k`.
private theorem readGroup_shift (preset : Preset) (config : Config) (k versionAt : Nat)
    (records : List Located) :
    ShiftedResult k versionAt (readGroup preset config (k + versionAt)
      (records.map (shiftLocated k))) (readGroup preset config versionAt records) := by
  unfold readGroup
  simp only [dropWhile_isBlock_shift, takeWhile_isBlock_shift]
  cases hd : records.dropWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK) with
  | nil => exact shiftedResult_error rfl
  | cons st tail =>
    by_cases ht : st.2.type = COMPRESSED_BEACON_STATE
    rotate_left
    · simp only [List.map_cons, shiftLocated, ite_eq_right ht]
      exact shiftedResult_error rfl
    simp only [List.map_cons, shiftLocated, ite_eq_left ht, splitIndices_shift]
    cases hi : splitIndices tail with
    | none => exact shiftedResult_error rfl
    | some triple =>
      obtain ⟨others, bi, si⟩ := triple
      simp only [Option.map_some, find?_eraType_shift, map_snd_shift]
      cases ho : others.find? (ERA_TYPES.contains ·.2.type) with
      | some r => exact shiftedResult_error rfl
      | none =>
        simp only [Option.map_none]
        cases hsi : E2store.readIndex si.2.data with
        | error e => exact shiftedResult_error rfl
        | ok idx =>
          simp only [Except.mapError, ok_bind, stateOffsets_shift_iff]
          by_cases hp : idx.offsets.map ((si.1 : Int) + ·) = [(st.1 : Int)]
          rotate_left
          · simp only [ite_eq_right hp]
            exact shiftedResult_error rfl
          simp only [ite_eq_left hp]
          cases hd : Networking.Snappy.decodeFrames st.2.data with
          | error e => exact shiftedResult_error rfl
          | ok bytes =>
            simp only [ok_bind]
            cases hs : Ssz.SszType.deserialize
              (BeaconState preset (forkAtSlot preset config idx.startingNumber)) bytes with
            | error e => exact shiftedResult_error rfl
            | ok state =>
              simp only [ok_bind]
              by_cases hr : state.slot.toNat = idx.startingNumber ∧
                  idx.startingNumber % preset.SLOTS_PER_HISTORICAL_ROOT.toNat = 0
              rotate_left
              · simp only [ite_eq_right hr]
                exact shiftedResult_error rfl
              simp only [ite_eq_left hr]
              by_cases hv : state.forkVersions.currentVersion =
                  config.forkVersion (forkAtSlot preset config idx.startingNumber)
              rotate_left
              · simp only [ite_eq_right hv]
                exact shiftedResult_error rfl
              simp only [ite_eq_left hv, List.isEmpty_map, Option.isNone_map]
              by_cases gen : idx.startingNumber / preset.SLOTS_PER_HISTORICAL_ROOT.toNat = 0
              · simp only [ite_eq_left gen]
                split
                · exact shiftedResult_ok rfl rfl
                · exact shiftedResult_error rfl
              simp only [ite_eq_right gen]
              cases bi with
              | none => exact shiftedResult_error rfl
              | some br =>
                simp only [Option.map_some, shiftLocated]
                cases hb : E2store.readIndex br.2.data with
                | error e => exact shiftedResult_error rfl
                | ok ix =>
                  simp only [ok_bind]
                  split
                  rotate_left
                  · exact shiftedResult_error rfl
                  simp only [indexedSlots_shift, checkEmptySlots_shift]
                  have hm := matchBlocks_shift k (indexedSlots versionAt br.1 ix)
                    (records.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK))
                  cases x : matchBlocks ((indexedSlots versionAt br.1 ix).map (shiftTarget k))
                      ((records.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)).map
                        (shiftLocated k)) <;>
                    cases y : matchBlocks (indexedSlots versionAt br.1 ix)
                      (records.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)) <;>
                    simp only [x, y, Except.mapError, Except.ok.injEq,
                      Except.error.injEq, reduceCtorEq] at hm
                  · exact shiftedResult_error hm
                  · rename_i left right
                    subst right
                    simp only [ok_bind]
                    cases left.mapM (fun t => readBlock preset config state t.1 t.2) with
                    | error e => exact shiftedResult_error rfl
                    | ok blocks =>
                      simp only [ok_bind]
                      cases checkEmptySlots state versionAt br.1 ix with
                      | error e => exact shiftedResult_error rfl
                      | ok result => cases result; exact shiftedResult_ok rfl rfl

/-! ### The groups of joined records -/

-- The records of a file, each at its position when the file starts at `pos`.
private def locateRecords (pos : Nat) (records : List Record) : List Located :=
  (E2store.recordStarts pos records).zip records

-- A group of located records, with its Version position and its records moved up by `k`.
private def shiftRecordGroup (k : Nat) (group : Nat × List Located) :=
  (k + group.1, group.2.map (shiftLocated k))

-- The groups of the records of a file, as the era decoder forms them.
private def recordGroups (records : List Record) := groupsOf (locateRecords 0 records)

private theorem locateRecords_cons (pos : Nat) (r : Record) (rs : List Record) :
    locateRecords pos (r :: rs) = (pos, r) :: locateRecords (pos + 8 + r.data.size) rs := by
  rw [locateRecords, E2store.recordStarts_cons, List.zip_cons_cons]
  rfl

private theorem locateRecords_add (k pos : Nat) (rs : List Record) :
    locateRecords (k + pos) rs = (locateRecords pos rs).map (shiftLocated k) := by
  induction rs generalizing pos with
  | nil => simp [locateRecords]
  | cons r rs ih =>
    rw [locateRecords_cons, locateRecords_cons, List.map_cons, ← ih]
    simp only [shiftLocated, Nat.add_assoc]

private theorem locateRecords_append (xs ys : List Record) :
    locateRecords 0 (xs ++ ys) =
      locateRecords 0 xs ++ (locateRecords 0 ys).map (shiftLocated (E2store.encodedSize xs)) := by
  rw [← locateRecords_add, Nat.add_zero]
  unfold locateRecords
  rw [E2store.recordStarts_append, Nat.zero_add,
    List.zip_append (E2store.length_recordStarts _ _)]

private theorem groupsOf_map_shift (k : Nat) (records : List Located) :
    groupsOf (records.map (shiftLocated k)) = (groupsOf records).map (shiftRecordGroup k) := by
  cases records with
  | nil => simp
  | cons x xs =>
    rw [List.map_cons, groupsOf_cons, groupsOf_cons, List.map_cons, List.takeWhile_map,
      List.dropWhile_map]
    have h := groupsOf_map_shift k (xs.dropWhile (·.2.type != VERSION))
    exact congrArg (List.cons (shiftRecordGroup k (x.1, xs.takeWhile (·.2.type != VERSION)))) h
termination_by records.length
decreasing_by exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

-- The scan for the next Version record stops at the first one.
private theorem split_at_version (xs : List Located) (r : Located) (ys : List Located)
    (h : r.2.type = VERSION) :
    let notVersion := fun x : Located => x.2.type != VERSION
    (xs ++ r :: ys).takeWhile notVersion = xs.takeWhile notVersion ∧
      (xs ++ r :: ys).dropWhile notVersion = xs.dropWhile notVersion ++ r :: ys := by
  induction xs with
  | nil => simp [h]
  | cons x xs ih =>
    dsimp only at ih ⊢
    simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons]
    split
    · rw [ih.1, ih.2]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

private theorem groupsOf_append_version (xs : List Located) (r : Located) (ys : List Located)
    (h : r.2.type = VERSION) :
    groupsOf (xs ++ r :: ys) = groupsOf xs ++ groupsOf (r :: ys) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.cons_append, groupsOf_cons, groupsOf_cons x xs, List.cons_append,
      (split_at_version xs r ys h).1, (split_at_version xs r ys h).2,
      groupsOf_append_version _ r ys h]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

private theorem recordGroups_append {x y : ByteArray} {xs ys : List Record}
    (a : E2store.decodeFile x = .ok xs) (b : E2store.decodeFile y = .ok ys) :
    recordGroups (xs ++ ys) =
      recordGroups xs ++ (recordGroups ys).map (shiftRecordGroup x.size) := by
  obtain ⟨ax, -, -⟩ := E2store.decodeFile_eq_ok_iff.mp a
  obtain ⟨-, hy, -⟩ := E2store.decodeFile_eq_ok_iff.mp b
  rw [E2store.size_of_encode_eq_ok (E2store.encode_decode ax)]
  unfold recordGroups
  rw [locateRecords_append, ← groupsOf_map_shift]
  cases ys with
  | nil => cases hy
  | cons r ys =>
    rw [locateRecords_cons, List.map_cons]
    exact groupsOf_append_version _ _ _ (Option.some.inj hy)

/-! ### Joining two files -/

-- The reader of one located group.
private def readLocatedGroup (preset : Preset) (config : Config) (group : Nat × List Located) :=
  readGroup preset config group.1 group.2

private theorem decodeEra_eq_mapM {x : ByteArray} {xs : List Record}
    (a : E2store.decodeFile x = .ok xs) (preset : Preset) (config : Config) :
    decodeEra preset config x = (recordGroups xs).mapM (readLocatedGroup preset config) := by
  unfold decodeEra
  rw [a]
  rfl

private theorem decodeFile_of_decodeEra {preset : Preset} {config : Config} {x : ByteArray}
    {groups : List (EraGroup preset)} (h : decodeEra preset config x = .ok groups) :
    ∃ records, E2store.decodeFile x = .ok records := by
  unfold decodeEra at h
  cases hx : E2store.decodeFile x with
  | error e => rw [hx] at h; cases h
  | ok records => exact ⟨_, rfl⟩

-- The groups of an accepted file start at the Version records of the record groups.
private theorem versionAts_eq {preset : Preset} {config : Config} {x : ByteArray}
    {groups : List (EraGroup preset)} {records : List Record}
    (h : decodeEra preset config x = .ok groups) (a : E2store.decodeFile x = .ok records) :
    groups.map EraGroup.versionAt = (recordGroups records).map Prod.fst := by
  rw [decodeEra_eq_mapM a] at h
  refine map_of_mapM_ok (fun t g hg => ?_) h
  exact (readGroup_shift preset config 0 t.1 t.2).2 g hg

private theorem mapError_bind_bind {α β γ : Type} (f : α → β → γ) (a : Except EraError α)
    (b : Except EraError β) :
    (do let x ← a; let y ← b; pure (f x y) : Except EraError γ).mapError EraError.code =
      (do let x ← a.mapError EraError.code; let y ← b.mapError EraError.code; pure (f x y)) := by
  cases a <;> cases b <;> rfl

private theorem mapM_readGroup_shift (preset : Preset) (config : Config) (k : Nat)
    (groups : List (Nat × List Located)) :
    ((groups.map (shiftRecordGroup k)).mapM (readLocatedGroup preset config)).mapError
        EraError.code =
      ((groups.mapM (readLocatedGroup preset config)).map
        (List.map (EraGroup.shiftUp k))).mapError EraError.code := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    have head : (readLocatedGroup preset config (shiftRecordGroup k g)).mapError EraError.code =
        ((readLocatedGroup preset config g).map (EraGroup.shiftUp k)).mapError EraError.code :=
      (readGroup_shift preset config k g.1 g.2).1
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapError_bind_bind List.cons, head, ih]
    cases readLocatedGroup preset config g <;>
      cases gs.mapM (readLocatedGroup preset config) <;> rfl

/-- Up to error codes, two joined e2store files decode as the first failure in file order.

Without a failure, they decode to the groups of both, the right ones moved up by the left size. -/
theorem decodeEra_append_mapError (preset : Preset) (config : Config)
    -- The left and right byte arrays, and the e2store records they decode to.
    {x y : ByteArray} {leftRecords rightRecords : List Record}
    -- The left bytes decode as an e2store file.
    (leftE2 : E2store.decodeFile x = .ok leftRecords)
    -- The right bytes decode as an e2store file.
    (rightE2 : E2store.decodeFile y = .ok rightRecords) :
    -- Up to error codes, the joined bytes decode as the left ones, then the right ones, moved.
    (decodeEra preset config (x ++ y)).mapError EraError.code =
      (do
        let left ← (decodeEra preset config x).mapError EraError.code
        let right ← (decodeEra preset config y).mapError EraError.code
        pure (left ++ right.map (EraGroup.shiftUp x.size))) := by
  rw [decodeEra_eq_mapM (E2store.decodeFile_append leftE2 rightE2),
    recordGroups_append leftE2 rightE2, List.mapM_append, mapError_bind_bind (· ++ ·),
    mapM_readGroup_shift, decodeEra_eq_mapM leftE2, decodeEra_eq_mapM rightE2]
  cases (recordGroups leftRecords).mapM (readLocatedGroup preset config) <;>
    cases (recordGroups rightRecords).mapM (readLocatedGroup preset config) <;> rfl

private theorem decodeEra_append_eq_ok_iff {preset : Preset} {config : Config} {x y : ByteArray}
    {xs ys : List Record} (a : E2store.decodeFile x = .ok xs) (b : E2store.decodeFile y = .ok ys)
    (groups : List (EraGroup preset)) :
    decodeEra preset config (x ++ y) = .ok groups ↔
      ∃ left right, decodeEra preset config x = .ok left ∧
        decodeEra preset config y = .ok right ∧
        groups = left ++ right.map (EraGroup.shiftUp x.size) := by
  have h := decodeEra_append_mapError preset config a b
  cases ha : decodeEra preset config x <;> cases hb : decodeEra preset config y <;>
    cases hc : decodeEra preset config (x ++ y) <;>
    simp only [ha, hb, hc, Except.mapError, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Except.error.injEq, reduceCtorEq] at h ⊢ <;>
    simp_all [eq_comm]

/-- Two accepted era files, joined, decode to the left groups, then the right ones moved up. -/
theorem decodeEra_append {preset : Preset} {config : Config}
    -- The left and right byte arrays.
    {x y : ByteArray}
    -- The groups of the left and right files.
    {leftGroups rightGroups : List (EraGroup preset)}
    -- The left bytes decode as an era file.
    (left : decodeEra preset config x = .ok leftGroups)
    -- The right bytes decode as an era file.
    (right : decodeEra preset config y = .ok rightGroups) :
    -- The joined bytes decode to both, the right groups moved up by the size of the left bytes.
    decodeEra preset config (x ++ y) =
      .ok (leftGroups ++ rightGroups.map (EraGroup.shiftUp x.size)) := by
  obtain ⟨_, leftE2⟩ := decodeFile_of_decodeEra left
  obtain ⟨_, rightE2⟩ := decodeFile_of_decodeEra right
  exact (decodeEra_append_eq_ok_iff leftE2 rightE2 _).mpr ⟨_, _, left, right, rfl⟩

/-! ### Splitting a file -/

-- Each position among the record groups has a Version record there.
private theorem version_of_mem_groupsOf {records : List Located}
    (first : ∀ r ∈ records.head?, r.2.type = VERSION) {n : Nat}
    (h : n ∈ (groupsOf records).map Prod.fst) :
    ∃ r : Record, (n, r) ∈ records ∧ r.type = VERSION := by
  obtain ⟨⟨_, group⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨pre, post, r, split, version, -⟩ := split_of_mem_groupsOf first mem
  exact ⟨r, by rw [split]; simp, version⟩

private theorem split_of_mem_locateRecords {r : Record} {n : Nat} (rs : List Record)
    (pos : Nat) (h : (n, r) ∈ locateRecords pos rs) :
    ∃ l t, rs = l ++ r :: t ∧ pos + E2store.encodedSize l = n := by
  induction rs generalizing pos with
  | nil => simp [locateRecords] at h
  | cons a rs ih =>
    rw [locateRecords_cons, List.mem_cons] at h
    cases h with
    | inl eq =>
      cases eq
      exact ⟨[], rs, rfl, Nat.add_zero _⟩
    | inr h =>
      obtain ⟨l, t, eq, size⟩ := ih _ h
      refine ⟨a :: l, t, by rw [eq, List.cons_append], ?_⟩
      rw [E2store.encodedSize_cons]
      omega

-- Bytes whose records split after the size of a prefix split there into two decodable parts.
private theorem decode_split_of_encodedSize {l r : List Record} {x y : ByteArray}
    (h : E2store.decode (x ++ y) = .ok (l ++ r)) (size : E2store.encodedSize l = x.size) :
    E2store.decode x = .ok l ∧ E2store.decode y = .ok r := by
  have en := E2store.encode_decode h
  rw [E2store.encode_append] at en
  cases hl : E2store.encode l with
  | error => rw [hl] at en; cases en
  | ok a =>
    rw [hl] at en
    cases hr : E2store.encode r with
    | error => rw [hr] at en; cases en
    | ok b =>
      rw [hr] at en
      have eq : a ++ b = x ++ y := Except.ok.inj en
      have left := ByteArray.append_inj_left eq ((E2store.size_of_encode_eq_ok hl).trans size)
      subst a
      rw [ByteArray.append_right_inj] at eq
      subst b
      exact ⟨E2store.decode_encode hl, E2store.decode_encode hr⟩

private theorem decodeFile_split_of_versionAt {preset : Preset} {config : Config}
    {x y : ByteArray} {groups : List (EraGroup preset)}
    (h : decodeEra preset config (x ++ y) = .ok groups)
    (pos : 0 < x.size) (atStart : x.size ∈ groups.map EraGroup.versionAt) :
    ∃ l r, E2store.decodeFile x = .ok l ∧ E2store.decodeFile y = .ok r := by
  obtain ⟨rs, file⟩ := decodeFile_of_decodeEra h
  rw [versionAts_eq h file] at atStart
  obtain ⟨whole, first, valid⟩ := E2store.decodeFile_eq_ok_iff.mp file
  obtain ⟨r, hr, hv⟩ := version_of_mem_groupsOf (version_head_of_decodeFile file) atStart
  obtain ⟨l, t, eq, size⟩ := split_of_mem_locateRecords _ _ hr
  rw [Nat.zero_add] at size
  subst rs
  obtain ⟨left, right⟩ := decode_split_of_encodedSize whole size
  refine ⟨l, r :: t, E2store.decodeFile_eq_ok_iff.mpr ⟨left, ?_, ?_⟩,
    E2store.decodeFile_eq_ok_iff.mpr ⟨right, congrArg some hv, ?_⟩⟩
  · cases l with
    | nil => simp [← size] at pos
    | cons => exact first
  · exact fun s hs => valid s (List.mem_append_left _ hs)
  · exact fun s hs => valid s (List.mem_append_right _ hs)

-- An accepted file is nonempty, and its first group starts at position 0.
private theorem size_pos_and_zero_mem {preset : Preset} {config : Config} {x : ByteArray}
    {groups : List (EraGroup preset)} (h : decodeEra preset config x = .ok groups) :
    0 < x.size ∧ 0 ∈ groups.map EraGroup.versionAt := by
  obtain ⟨rs, file⟩ := decodeFile_of_decodeEra h
  rw [versionAts_eq h file]
  obtain ⟨whole, first, _⟩ := E2store.decodeFile_eq_ok_iff.mp file
  cases rs with
  | nil => cases first
  | cons r rs =>
    rw [E2store.size_of_encode_eq_ok (E2store.encode_decode whole), E2store.encodedSize_cons]
    refine ⟨by omega, ?_⟩
    rw [recordGroups, locateRecords_cons, groupsOf_cons, List.map_cons]
    exact List.mem_cons_self

/-- An accepted era file splits into two accepted files exactly at a positive group start. -/
theorem decodeEra_append_splits_iff {preset : Preset} {config : Config}
    -- The two byte halves and the decoded groups of their concatenation.
    {x y : ByteArray} {groups : List (EraGroup preset)}
    -- The concatenation decodes as an era file.
    (whole : decodeEra preset config (x ++ y) = .ok groups) :
    -- Both halves decode alone exactly when the left one is nonempty and ends at a group start.
    (∃ left right, decodeEra preset config x = .ok left ∧ decodeEra preset config y = .ok right) ↔
      0 < x.size ∧ x.size ∈ groups.map EraGroup.versionAt := by
  constructor
  · rintro ⟨ls, rs, a, b⟩
    have eq := Except.ok.inj (whole.symm.trans (decodeEra_append a b))
    obtain ⟨g, hg, zero⟩ := List.mem_map.mp (size_pos_and_zero_mem b).2
    rw [eq, List.map_append]
    refine ⟨(size_pos_and_zero_mem a).1, List.mem_append_right _
      (List.mem_map.mpr ⟨g.shiftUp x.size, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩)⟩
    exact (congrArg (x.size + ·) zero).trans (Nat.add_zero _)
  · rintro ⟨pos, start⟩
    obtain ⟨_, _, a, b⟩ := decodeFile_split_of_versionAt whole pos start
    obtain ⟨ls, rs, left, right, _⟩ := (decodeEra_append_eq_ok_iff a b _).mp whole
    exact ⟨ls, rs, left, right⟩

-- Of two joined accepted files, the groups before the cut are the left ones.
--
-- The groups from the cut on, moved down, are the right ones.
private theorem takeWhile_dropWhile_shifted {preset : Preset} {config : Config} {x : ByteArray}
    {ls : List (EraGroup preset)} (a : decodeEra preset config x = .ok ls)
    (rs : List (EraGroup preset)) :
    let gs := ls ++ rs.map (EraGroup.shiftUp x.size)
    let before := fun g : EraGroup preset => decide (g.versionAt < x.size)
    gs.takeWhile before = ls ∧ (gs.dropWhile before).map (EraGroup.shiftDown x.size) = rs := by
  intro gs before
  have left : ∀ g ∈ ls, before g = true := by
    intro g hg
    have hs := (E2store.readHeader_eq_ok (decodeEra_versionAt a hg)).1
    exact decide_eq_true (show g.versionAt < x.size by omega)
  have right : (rs.map (EraGroup.shiftUp x.size)).takeWhile before = [] ∧
      (rs.map (EraGroup.shiftUp x.size)).dropWhile before = rs.map (EraGroup.shiftUp x.size) := by
    cases rs with
    | nil => exact ⟨rfl, rfl⟩
    | cons g rs =>
      have he : before (g.shiftUp x.size) = false :=
        decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right x.size g.versionAt))
      simp [he]
  unfold gs
  rw [List.takeWhile_append_of_pos left, List.dropWhile_append_of_pos left,
    right.1, right.2, List.append_nil, List.map_map]
  simp [Function.comp_def, EraGroup.shiftDown_shiftUp]

/-- At a positive group start, the left half decodes to the groups that start before the cut. -/
theorem decodeEra_eq_takeWhile_of_append {preset : Preset} {config : Config}
    -- The two byte halves and the decoded groups of their concatenation.
    {x y : ByteArray} {groups : List (EraGroup preset)}
    -- The concatenation decodes as an era file.
    (whole : decodeEra preset config (x ++ y) = .ok groups)
    -- The left half is nonempty.
    (pos : 0 < x.size)
    -- The cut is at the Version record of a group.
    (boundary : x.size ∈ groups.map EraGroup.versionAt) :
    -- The left half decodes to the groups that start before the cut.
    decodeEra preset config x =
      .ok (groups.takeWhile (fun g => decide (g.versionAt < x.size))) := by
  obtain ⟨ls, rs, leftOk, rightOk⟩ := (decodeEra_append_splits_iff whole).mpr ⟨pos, boundary⟩
  rw [Except.ok.inj (whole.symm.trans (decodeEra_append leftOk rightOk)),
    (takeWhile_dropWhile_shifted leftOk rs).1]
  exact leftOk

/-- At a positive group start, the right half decodes to the later groups, moved down. -/
theorem decodeEra_eq_dropWhile_of_append {preset : Preset} {config : Config}
    -- The two byte halves and the decoded groups of their concatenation.
    {x y : ByteArray} {groups : List (EraGroup preset)}
    -- The concatenation decodes as an era file.
    (whole : decodeEra preset config (x ++ y) = .ok groups)
    -- The left half is nonempty.
    (pos : 0 < x.size)
    -- The cut is at the Version record of a group.
    (boundary : x.size ∈ groups.map EraGroup.versionAt) :
    -- The right half decodes to the groups from the cut on, moved down by the size of the left.
    decodeEra preset config y =
      .ok ((groups.dropWhile (fun g => decide (g.versionAt < x.size))).map
        (EraGroup.shiftDown x.size)) := by
  obtain ⟨ls, rs, leftOk, rightOk⟩ := (decodeEra_append_splits_iff whole).mpr ⟨pos, boundary⟩
  rw [Except.ok.inj (whole.symm.trans (decodeEra_append leftOk rightOk)),
    (takeWhile_dropWhile_shifted leftOk rs).2]
  exact rightOk

/-! ### Joining and splitting many files -/

-- The bytes of the pieces, joined in order.
private def joinBytes (pieces : List ByteArray) := pieces.foldr (· ++ ·) ByteArray.empty

private theorem joinBytes_append (xs ys : List ByteArray) :
    joinBytes (xs ++ ys) = joinBytes xs ++ joinBytes ys := by
  induction xs with
  | nil => exact ByteArray.empty_append.symm
  | cons x xs ih =>
    change x ++ joinBytes (xs ++ ys) = (x ++ joinBytes xs) ++ joinBytes ys
    rw [ih, ByteArray.append_assoc]

/-- Joining a nonempty list of accepted era files decodes to their groups, each moved up.

Each group moves up by the size of the files before its own. -/
theorem decodeEra_concat_of_mapM {preset : Preset} {config : Config}
    -- The list of era files and their decoded group lists.
    {pieces : List ByteArray} {pieceGroups : List (List (EraGroup preset))}
    -- The list of files is nonempty.
    (nonempty : pieces ≠ [])
    -- Each file decodes as an era file.
    (each : pieces.mapM (decodeEra preset config) = .ok pieceGroups) :
    -- The joined bytes decode to the groups of each file, after those of the files before it.
    decodeEra preset config (pieces.foldr (· ++ ·) ByteArray.empty) =
      .ok ((pieces.zip pieceGroups).foldr
        (fun t acc => t.2 ++ acc.map (EraGroup.shiftUp t.1.size)) []) := by
  induction pieces generalizing pieceGroups with
  | nil => exact (nonempty rfl).elim
  | cons x xs ih =>
    obtain ⟨gs, rest, a, b, rfl⟩ := mapM_cons_ok.mp each
    by_cases last : xs = []
    · subst xs
      simp [a]
    · exact decodeEra_append a (ih last b)

-- After an accepted file, a group start of the joined bytes past it is one of the next file.
private theorem mem_versionAts_of_shifted {preset : Preset} {config : Config} {x : ByteArray}
    {ls : List (EraGroup preset)} (a : decodeEra preset config x = .ok ls)
    (rs : List (EraGroup preset)) (n : Nat)
    (h : x.size + n ∈ (ls ++ rs.map (EraGroup.shiftUp x.size)).map EraGroup.versionAt) :
    n ∈ rs.map EraGroup.versionAt := by
  rw [List.map_append, List.mem_append] at h
  cases h with
  | inl left =>
    obtain ⟨g, hg, atPos⟩ := List.mem_map.mp left
    have hs := (E2store.readHeader_eq_ok (decodeEra_versionAt a hg)).1
    omega
  | inr right =>
    obtain ⟨_, hg, atPos⟩ := List.mem_map.mp right
    obtain ⟨g, mem, rfl⟩ := List.mem_map.mp hg
    exact List.mem_map.mpr ⟨g, mem, Nat.add_left_cancel atPos⟩

-- Every piece is nonempty and starts at the Version record of a group.
private def PiecesAligned {preset : Preset} (pieces : List ByteArray)
    (groups : List (EraGroup preset)) :=
  ∀ (pre : List ByteArray) (x : ByteArray) (post : List ByteArray), pieces = pre ++ x :: post →
    0 < x.size ∧ (joinBytes pre).size ∈ groups.map EraGroup.versionAt

private theorem piecesAligned_of_mapM {preset : Preset} {config : Config}
    {pieces : List ByteArray} {groups : List (EraGroup preset)}
    (whole : decodeEra preset config (joinBytes pieces) = .ok groups)
    {pieceGroups} (h : pieces.mapM (decodeEra preset config) = .ok pieceGroups) :
    PiecesAligned pieces groups := by
  intro pre x post eq
  subst pieces
  have each := mapM_ok_of_mem h
  obtain ⟨_, hx⟩ := each x (List.mem_append_right _ List.mem_cons_self)
  refine ⟨(size_pos_and_zero_mem hx).1, ?_⟩
  by_cases initial : pre = []
  · subst pre
    exact (size_pos_and_zero_mem whole).2
  obtain ⟨_, l⟩ := mapM_exists_ok
    (fun t ht => each t (List.mem_append_left (x :: post) ht) : ∀ t ∈ pre, _)
  obtain ⟨_, r⟩ := mapM_exists_ok
    (fun t ht => each t (List.mem_append_right pre ht) : ∀ t ∈ x :: post, _)
  rw [joinBytes_append] at whole
  exact ((decodeEra_append_splits_iff whole).mp ⟨_, _, decodeEra_concat_of_mapM initial l,
    decodeEra_concat_of_mapM (List.cons_ne_nil _ _) r⟩).2

private theorem mapM_of_piecesAligned {preset : Preset} {config : Config}
    {pieces : List ByteArray} {groups : List (EraGroup preset)}
    (whole : decodeEra preset config (joinBytes pieces) = .ok groups)
    (aligned : PiecesAligned pieces groups) :
    ∃ pieceGroups, pieces.mapM (decodeEra preset config) = .ok pieceGroups := by
  induction pieces generalizing groups with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [joinBytes, List.foldr_cons, List.foldr_nil, ByteArray.append_empty] at whole
      exact ⟨[groups], mapM_cons_ok.mpr ⟨groups, [], whole, rfl, rfl⟩⟩
    | cons y ys =>
      have pos := (aligned [] x (y :: ys) rfl).1
      have start := (aligned [x] y ys rfl).2
      simp only [joinBytes, List.foldr_cons, List.foldr_nil, ByteArray.append_empty] at start
      change decodeEra preset config (x ++ joinBytes (y :: ys)) = .ok groups at whole
      obtain ⟨ls, rs, a, b⟩ := (decodeEra_append_splits_iff whole).mpr ⟨pos, start⟩
      have eq := Except.ok.inj (whole.symm.trans (decodeEra_append a b))
      have tail : PiecesAligned (y :: ys) rs := by
        intro pre z post e
        obtain ⟨nonempty, start⟩ := aligned (x :: pre) z post (congrArg (List.cons x) e)
        change (x ++ joinBytes pre).size ∈ groups.map EraGroup.versionAt at start
        rw [ByteArray.size_append, eq] at start
        exact ⟨nonempty, mem_versionAts_of_shifted a rs _ start⟩
      obtain ⟨out, hout⟩ := ih b tail
      exact ⟨ls :: out, mapM_cons_ok.mpr ⟨ls, out, a, hout, rfl⟩⟩

/-- The pieces of an accepted era file decode alone exactly when each one starts a group.

Each piece must be nonempty and start at the Version record of a group of the joined file. -/
theorem decodeEra_partition_iff {preset : Preset} {config : Config}
    -- The byte pieces and the decoded groups of their concatenation.
    {pieces : List ByteArray} {groups : List (EraGroup preset)}
    -- The joined pieces decode as an era file.
    (whole : decodeEra preset config (pieces.foldr (· ++ ·) ByteArray.empty) = .ok groups) :
    -- Every piece decodes alone exactly when each one is nonempty and starts a group.
    (∃ pieceGroups, pieces.mapM (decodeEra preset config) = .ok pieceGroups) ↔
      ∀ (pre : List ByteArray) (x : ByteArray) (post : List ByteArray),
        pieces = pre ++ x :: post →
        0 < x.size ∧
          (pre.foldr (· ++ ·) ByteArray.empty).size ∈ groups.map EraGroup.versionAt :=
  ⟨fun ⟨_, each⟩ => piecesAligned_of_mapM whole each, mapM_of_piecesAligned whole⟩

end EthLib.Consensus.History
