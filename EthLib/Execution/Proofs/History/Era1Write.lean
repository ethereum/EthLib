module

public import EthLib.Execution.Proofs.History.Era1
public import EthLib.Serialization.Proofs.E2store
public import EthLib.Networking.Proofs.Snappy.FrameEncode
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.U256

/-!
# Proofs: the writer of an era1 file

Contents that the reader read from a file, written again, read back with the same contents.

Only the offsets of the index change, to those of the writer, since it compresses each part anew.
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Serialization

/-- The four records of a block, as the writer makes them. -/
private def blockTuple (block : Era1Block) : E2store.Record × E2store.Record × E2store.Record ×
    E2store.Record :=
  match era1BlockRecords block with
  | [h, b, r, t] => (h, b, r, t)
  | _ => ({ type := 0, data := .empty }, { type := 0, data := .empty },
      { type := 0, data := .empty }, { type := 0, data := .empty })

/-- A read block has the parts of the decompressed records and the 32 bytes of the difficulty. -/
private theorem readBlock_parts {start i : Nat} {h b r t : E2store.Record}
    {block : Era1Block} {difficulty : Nat} {parent : Base.Hash32}
    -- The four records read as a block.
    (hr : readBlock start i (h, b, r, t) = .ok (block, difficulty, parent)) :
    -- The header record decompresses to the header.
    Networking.Snappy.decodeFrames h.data = .ok block.header ∧
      -- The body record decompresses to the body.
      Networking.Snappy.decodeFrames b.data = .ok block.body ∧
      -- The receipts record decompresses to the receipts.
      Networking.Snappy.decodeFrames r.data = .ok block.receipts ∧
      -- The last record holds 32 bytes, the total difficulty in little-endian order.
      ∃ x, bytes32Of t = .ok x ∧
        block.totalDifficulty = BitVec.ofNat 256 (Base.ByteOrder.ofLE x) := by
  unfold readBlock decompressRecord at hr
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at hr
  repeat (first | (split at hr <;> try cases hr))
  rename_i _ _ hd _ _ hb _ _ hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x hx _ _
  exact ⟨Base.mapError_ok_iff.mp hd, Base.mapError_ok_iff.mp hb, Base.mapError_ok_iff.mp hr,
    x, hx, rfl⟩

/-- The block that the writer made of a read block reads back as that block. -/
private theorem readBlock_blockTuple {start i : Nat} {h b r t : E2store.Record}
    {block : Era1Block} {difficulty : Nat} {parent : Base.Hash32}
    (hr : readBlock start i (h, b, r, t) = .ok (block, difficulty, parent)) :
    readBlock start i (blockTuple block) = .ok (block, difficulty, parent) := by
  obtain ⟨hh, hb, hrc, x, hx, htd⟩ := readBlock_parts hr
  have e : blockTuple block =
      (⟨COMPRESSED_HEADER, Networking.Snappy.encodeFrames block.header⟩,
        ⟨COMPRESSED_BODY, Networking.Snappy.encodeFrames block.body⟩,
        ⟨COMPRESSED_RECEIPTS, Networking.Snappy.encodeFrames block.receipts⟩,
        ⟨TOTAL_DIFFICULTY,
          ⟨(Base.ByteOrder.toLE 32 block.totalDifficulty.toNat).toArray⟩⟩) := rfl
  have key : readBlock start i (blockTuple block) = readBlock start i (h, b, r, t) := by
    rw [e]
    unfold readBlock
    simp only [hx]
    simp only [decompressRecord, hh, hb, hrc, bytes32Of, Base.exactBytes_mk_toArray,
      Networking.Proofs.Snappy.FrameEncode.decodeFrames_encodeFrames]
    have td := (Base.U256.ofNat_ofLE_toLE block.totalDifficulty).trans htd
    simp only [bind, Except.bind, td]
  rw [key]
  exact hr

/-- Reading blocks reads on from the first block if it passes its checks. -/
private theorem readBlocks_cons_of {start i : Nat} {before : Option (Base.Hash32 × Nat)}
    {r : E2store.Record × E2store.Record × E2store.Record × E2store.Record}
    {rest : List (E2store.Record × E2store.Record × E2store.Record × E2store.Record)}
    {block : Era1Block} {difficulty : Nat} {parent : Base.Hash32} {bs : List Era1Block}
    -- The first four records read as block `i`, with its difficulty and its parent hash.
    (hr : readBlock start i r = .ok (block, difficulty, parent))
    -- The parent hash is the hash of the block before, and the total difficulty adds this one.
    (hlink : ∀ hash tdBefore, before = some (hash, tdBefore) →
      parent = hash ∧ block.totalDifficulty.toNat = tdBefore + difficulty)
    -- A first block numbered 0 with no block before has its difficulty as total difficulty.
    (hfirst : before = none → start = 0 → block.totalDifficulty.toNat = difficulty)
    -- The rest read as the blocks after it, with its hash and total difficulty before them.
    (hbs : readBlocks start (i + 1)
      (some (Cryptography.Hash.Keccak.keccak256 block.header, block.totalDifficulty.toNat))
      rest = .ok bs) :
    -- All the records read as that block, then those.
    readBlocks start i before (r :: rest) = .ok (block :: bs) := by
  rw [readBlocks]
  simp only [hr, bind, Except.bind, hbs]
  rcases before with _ | ⟨hash, tdBefore⟩
  · have := hfirst rfl
    by_cases hs : start = 0
    · simp [hs, this, pure, Except.pure]
    · simp [hs, pure, Except.pure]
  · obtain ⟨h1, h2⟩ := hlink hash tdBefore rfl
    simp [h1, h2, pure, Except.pure]

/-- Reading the written tuples of read blocks gives those blocks again. -/
private theorem readBlocks_blockTuple {start : Nat}
    {ts : List (E2store.Record × E2store.Record × E2store.Record × E2store.Record)}
    {blocks : List Era1Block} :
    ∀ {i : Nat} {before : Option (Base.Hash32 × Nat)},
      readBlocks start i before ts = .ok blocks →
        readBlocks start i before (blocks.map blockTuple) = .ok blocks := by
  induction ts generalizing blocks with
  | nil =>
    intro i before h
    rw [readBlocks] at h
    cases h
    rfl
  | cons r rest ih =>
    intro i before h
    obtain ⟨block, difficulty, parent, bs, hr, hlink, hfirst, hbs, rfl⟩ := readBlocks_link h
    obtain ⟨h0, b0, r0, t0⟩ := r
    exact readBlocks_cons_of (readBlock_blockTuple hr) hlink hfirst (ih hbs)

/-- Records that do not start with a CompressedHeader take no block. -/
private theorem takeBlocks_stop {rs : List E2store.Record}
    (h : ∀ r ∈ rs.head?, r.type ≠ COMPRESSED_HEADER) : takeBlocks rs = ([], rs) := by
  match rs with
  | a :: b :: c :: d :: rest =>
    rw [takeBlocks_cons, ite_eq_right]
    exact fun hc => h a rfl hc.1
  | [] | [_] | [_, _] | [_, _, _] => simp [takeBlocks, takeBlocks.go]

/-- The records of some blocks, then records that take no block, give those blocks and the rest. -/
private theorem takeBlocks_flatMap (rest : List E2store.Record)
    -- The records after the blocks take no block.
    (hrest : takeBlocks rest = ([], rest)) :
    -- The written records of any blocks, then those, give the tuples of the blocks and the rest.
    ∀ blocks : List Era1Block,
      takeBlocks (blocks.flatMap era1BlockRecords ++ rest) = (blocks.map blockTuple, rest)
  | [] => by simpa using hrest
  | block :: blocks => by
    have e : era1BlockRecords block = [(blockTuple block).1, (blockTuple block).2.1,
        (blockTuple block).2.2.1, (blockTuple block).2.2.2] := rfl
    rw [List.flatMap_cons, e]
    simp only [List.cons_append, List.nil_append]
    rw [takeBlocks_cons, ite_eq_left ⟨rfl, rfl, rfl, rfl⟩, takeBlocks_flatMap rest hrest blocks]
    rfl

/-- The records of a block have fixed types. -/
private theorem era1BlockRecords_type (block : Era1Block) (r : E2store.Record)
    (hr : r ∈ era1BlockRecords block) : r.type ≠ E2store.VERSION := by
  simp only [era1BlockRecords, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (by decide : COMPRESSED_HEADER ≠ E2store.VERSION)
  · exact (by decide : COMPRESSED_BODY ≠ E2store.VERSION)
  · exact (by decide : COMPRESSED_RECEIPTS ≠ E2store.VERSION)
  · exact (by decide : TOTAL_DIFFICULTY ≠ E2store.VERSION)

/-- The era1 writer succeeds exactly when the first number and every record fit their sizes. -/
theorem encodeEra1_ok_iff {era1 : Era1} :
    -- The writer gives bytes exactly when the facts below hold.
    (∃ out, encodeEra1 era1 = .ok out) ↔
      -- The first number fits the 8 bytes of the index.
      era1.startingNumber < 2 ^ 64 ∧
      -- Each record before the index has fewer than `2^32` bytes of data.
      (∀ record ∈ era1FrontRecords era1, record.data.size < 2 ^ 32) ∧
      -- So has the index: 8 bytes for the first number, for each block and for the count.
      16 + 8 * era1.blocks.length < 2 ^ 32 := by
  -- The index record of the writer, of 8 bytes per word.
  have hidx : (E2store.encodeIndex ⟨era1.startingNumber, era1Offsets era1⟩).size =
      16 + 8 * era1.blocks.length := by
    simp only [E2store.encodeIndex, E2store.uint64Bytes, E2store.int64Bytes, ByteArray.size,
      List.size_toArray, List.length_append, Vector.length_toList, List.length_flatMap,
      era1Offsets, List.length_map, E2store.length_groupStarts]
    simp [List.map_const', Function.comp_def, E2store.length_groupStarts]
    omega
  unfold encodeEra1
  by_cases hs : era1.startingNumber < 2 ^ 64
  · simp only [hs, ↓reduceIte, true_and]
    constructor
    · rintro ⟨out, h⟩
      obtain ⟨hsz, -⟩ := E2store.encode_eq_ok_iff.mp (Base.mapError_ok_iff.mp h)
      refine ⟨fun r hr => hsz r (List.mem_append_left _ hr), ?_⟩
      have := hsz _ (List.mem_append_right _ (List.mem_singleton_self _))
      rwa [hidx] at this
    · rintro ⟨hf, hi⟩
      refine ⟨_, Base.mapError_ok_iff.mpr (E2store.encode_eq_ok_iff.mpr ⟨fun r hr => ?_, rfl⟩)⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hf r hr
      · rw [List.mem_singleton.mp hr]
        exact hidx ▸ hi
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Contents that the reader read from a file, written again, read back with the same contents.

Only the offsets change, to those of the writer.

If the written file has fewer than `2^63` bytes, each offset fits in 8 signed bytes. -/
theorem decodeEra1_encodeEra1 {bytes out : ByteArray} {era1 : Era1}
    (decoded : decodeEra1 bytes = .ok era1) (written : encodeEra1 era1 = .ok out)
    (fits : out.size < 2 ^ 63) :
    decodeEra1 out = .ok { era1 with offsets := era1Offsets era1 } := by
  obtain ⟨tuples, hrb0⟩ := decodeEra1_readBlocks decoded
  have hstart := decodeEra1_startingNumber_lt decoded
  have hothers := fun r => decodeEra1_others decoded (record := r)
  have hlen := decodeEra1_blocks_length_le decoded
  have hacc := decodeEra1_accumulator decoded
  have hrb := readBlocks_blockTuple hrb0
  unfold encodeEra1 era1Offsets at written
  simp only [hstart, ↓reduceIte] at written
  generalize hidx : E2store.encodeIndex _ = idxData at written
  obtain ⟨hsizes, hout⟩ := E2store.encode_eq_ok_iff.mp (Base.mapError_ok_iff.mp written)
  generalize hfront : era1FrontRecords era1 = front at hidx hsizes hout written
  -- The size of the written bytes: the records before the index, then the index record.
  have hsize : out.size = E2store.encodedSize front + 8 + idxData.size := by
    rw [E2store.size_of_encode_eq_ok (Base.mapError_ok_iff.mp written)]
    simp only [E2store.encodedSize_append, E2store.encodedSize_cons, E2store.encodedSize_nil]
    omega
  -- The blocks, as groups of four records, and the records before the index.
  have hgroups : ∀ g ∈ era1.blocks.map era1BlockRecords, g.length = 4 := by
    intro g hg
    obtain ⟨block, -, rfl⟩ := List.mem_map.mp hg
    rfl
  have hfsum : 8 + E2store.encodedSize (era1.blocks.map era1BlockRecords).flatten ≤
      E2store.encodedSize front := by
    rw [← hfront, era1FrontRecords, ← List.flatMap_def]
    simp only [List.cons_append, E2store.encodedSize_cons, E2store.encodedSize_append]
    omega
  -- Each offset of the index lies in the range of 8 signed bytes.
  have hrange : ∀ offset ∈ ((E2store.groupStarts 8 (era1.blocks.map era1BlockRecords)).map
      fun (start : Nat) => (start : Int) - (E2store.encodedSize front : Nat)),
      -2 ^ 63 ≤ offset ∧ offset < 2 ^ 63 := by
    intro offset hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    have h1 := E2store.le_of_mem_groupStarts _ 8 s hs
    omega
  have hlen' : era1.blocks.length ≤ 8192 := hlen
  have hread := E2store.readIndex_encodeIndex
    (index := ⟨era1.startingNumber, (E2store.groupStarts 8 (era1.blocks.map era1BlockRecords)).map
      fun (start : Nat) => (start : Int) - (E2store.encodedSize front : Nat)⟩)
    hstart (by simp [E2store.length_groupStarts]; omega) hrange
  rw [hidx] at hread
  obtain ⟨accRec, haccRec⟩ : ∃ r : E2store.Record,
      r = ⟨ACCUMULATOR, ⟨era1.accumulator.toArray⟩⟩ := ⟨_, rfl⟩
  obtain ⟨idxRec, hidxRec⟩ : ∃ r : E2store.Record, r = ⟨BLOCK_INDEX, idxData⟩ :=
    ⟨_, rfl⟩
  rw [← hidxRec] at hsizes hout written
  have hfront' : front = ⟨E2store.VERSION, .empty⟩ :: (era1.blocks.flatMap era1BlockRecords ++
      (era1.others ++ [accRec])) := by
    rw [← hfront, era1FrontRecords, haccRec]
    simp
  have hdec := E2store.decode_encode (Base.mapError_ok_iff.mp written)
  -- The others take no type of the era1 document, so no block, and not a Version record.
  have hhead : ∀ r ∈ (era1.others ++ [accRec, idxRec]).head?, r.type ≠ COMPRESSED_HEADER := by
    intro r hr
    cases ho : era1.others with
    | nil =>
      rw [ho] at hr
      simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hr
      subst hr
      rw [haccRec]
      exact (by decide : ACCUMULATOR ≠ COMPRESSED_HEADER)
    | cons o os =>
      rw [ho] at hr
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hr
      have hro : r = o := by first | exact hr | exact hr.symm
      subst hro
      have := hothers r (by rw [ho]; simp)
      intro h
      rw [h] at this
      revert this
      decide
  have hfile : E2store.decodeFile out = .ok (front ++ [idxRec]) := by
    refine E2store.decodeFile_eq_ok_iff.mpr ⟨hdec, ?_, fun r hr ht => ?_⟩
    · rw [hfront']
      simp
    · rw [hfront'] at hr
      simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false,
        List.cons_append] at hr
      rcases hr with hv | ((⟨block, -, hb⟩ | ho | ha) | hi)
      · rw [hv]; rfl
      · exact absurd ht (era1BlockRecords_type block r hb)
      · have := hothers r ho
        rw [ht] at this
        exact absurd (by decide) this
      · rw [ha, haccRec] at ht
        exact absurd ht (by decide : ACCUMULATOR ≠ E2store.VERSION)
      · rw [hi, hidxRec] at ht
        exact absurd ht (by decide : BLOCK_INDEX ≠ E2store.VERSION)
  have htake : takeBlocks ((front ++ [idxRec]).drop 1) =
      (era1.blocks.map blockTuple, era1.others ++ [accRec, idxRec]) := by
    rw [hfront']
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc,
      List.nil_append]
    rw [takeBlocks_flatMap _ (takeBlocks_stop hhead)]
  have hsplit : splitLastTwo (era1.others ++ [accRec, idxRec]) =
      some (era1.others, accRec, idxRec) := splitLastTwo_eq_some_iff.mpr rfl
  generalize hoffs : (E2store.groupStarts 8 (era1.blocks.map era1BlockRecords)).map
      (fun (start : Nat) => (start : Int) - (E2store.encodedSize front : Nat))
      = offs at hread hrange
  -- The offsets that the reader finds are those of the writer.
  have hoffsEq : era1Offsets era1 = offs := by
    rw [← hoffs, ← hfront]
    rfl
  rw [hoffsEq]
  unfold decodeEra1
  rw [hfile]
  simp only [Except.mapError, bind, Except.bind, htake, hsplit]
  have htr : accRec.type = ACCUMULATOR ∧ idxRec.type = BLOCK_INDEX :=
    ⟨by rw [haccRec], by rw [hidxRec]⟩
  have hfind : era1.others.find? (fun x => ERA1_TYPES.contains x.type) = none :=
    List.find?_eq_none.mpr fun o ho => by simpa using hothers o ho
  have hdata : idxRec.data = idxData := by rw [hidxRec]
  have hb32 : bytes32Of accRec = .ok era1.accumulator := by
    rw [haccRec]
    simp [bytes32Of]
  rw [hdata]
  simp only [hfind, htr, hread, hb32, hacc, hrb, and_self, List.length_map,
    ↓reduceIte]
  -- The reader finds the start of the index record where the writer put it.
  have hstartIdx : out.size - 8 - idxData.size =
      E2store.encodedSize front := by omega
  -- Each block takes four records, after the Version record.
  have hfrontLen : 1 + 4 * era1.blocks.length ≤ front.length := by
    rw [hfront']
    simp only [List.length_cons, List.length_append,
      Base.length_flatMap_eq_mul (f := era1BlockRecords) (k := 4) fun _ _ => rfl]
    omega
  have hcheck : (List.range era1.blocks.length).find? (fun i =>
      decide (((out.size - 8 - idxData.size : Nat) : Int) + offs.toArray.getD i 0 ≠
        ((E2store.recordStarts 0 (front ++ [idxRec])).toArray.getD (1 + 4 * i) 0 : Nat))) =
        none := by
    refine List.find?_eq_none.mpr fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have e1 : (E2store.recordStarts 0 (front ++ [idxRec])).toArray.getD (1 + 4 * i) 0 =
        (E2store.groupStarts 8 (era1.blocks.map era1BlockRecords))[i]?.getD 0 := by
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      rw [hfront', List.cons_append, E2store.recordStarts_cons,
        List.append_assoc, List.append_assoc,
        List.flatMap_def, E2store.getElem?_groupStarts (by decide) (era1.others ++ [accRec, idxRec])
          _ hgroups 8 i (by simpa using hi'), Nat.add_comm 1, List.getElem?_cons_succ]
      rfl
    have e2 : offs.toArray.getD i 0 =
        (((E2store.groupStarts 8 (era1.blocks.map era1BlockRecords))[i]?.getD 0 : Nat) : Int) -
          (E2store.encodedSize front : Nat) := by
      rw [← hoffs]
      simp [Array.getD_eq_getD_getElem?, List.getElem?_map]
      obtain ⟨s, hs⟩ : ∃ s, (E2store.groupStarts 8 (era1.blocks.map era1BlockRecords))[i]? =
          some s := by
        refine Option.isSome_iff_exists.mp ?_
        simp [E2store.length_groupStarts, hi']
      simp [hs]
    rw [e1, e2, hstartIdx]
    simp only [decide_eq_true_eq]
    omega
  rw [ite_eq_left hlen, ite_eq_left (by rw [← hoffs]; simp [E2store.length_groupStarts]), hcheck]
  rfl

end EthLib.Execution.History
