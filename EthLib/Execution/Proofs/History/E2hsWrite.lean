module

public import EthLib.Execution.Proofs.History.E2hs
public import EthLib.Serialization.Proofs.E2store
public import EthLib.Networking.Proofs.Snappy.FrameEncode
public import EthLib.Serialization.Proofs.Ssz.Typed.Container
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
import EthLib.Serialization.Proofs.Ssz.Typed.Bounds

/-!
# Proofs: the writer of an e2hs file

The conditions for writing an e2hs file, and a round trip of contents that the reader accepted.

When the writer succeeds on them, with fewer than `2^63` bytes, the written file reads back.

Only the offsets of the index change, to those of the writer, since it compresses each part anew.
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Serialization

/-- A header with its proof reads back from its bytes. -/
private instance : Ssz.LawfulSszType HeaderWithProof :=
  Ssz.LawfulSszType.container (by simp [Ssz.SszFields.descs]) (fun _ => rfl) (fun _ => rfl)

/-- A header with its proof has at most 3080 bytes of SSZ: two 4-byte offsets and the two limits. -/
private theorem maxSize_headerWithProof :
    (Ssz.SszType.desc HeaderWithProof).maxSize = some 3080 := by
  decide

/-- The three records of a block, as a list. -/
private def tripleList (t : E2store.Record × E2store.Record × E2store.Record) :
    List E2store.Record :=
  [t.1, t.2.1, t.2.2]

/-- Records that do not start with a CompressedHeaderWithProof take no block. -/
private theorem takeTriples_stop {rs : List E2store.Record}
    (h : ∀ r ∈ rs.head?, r.type ≠ COMPRESSED_HEADER_WITH_PROOF) : takeTriples rs = ([], rs) := by
  match rs with
  | a :: b :: c :: rest =>
    rw [takeTriples_cons, ite_eq_right]
    exact fun hc => h a rfl hc.1
  | [] | [_] | [_, _] => simp [takeTriples, takeTriples.go]

/-- The records of some blocks, then records that take no block, give those blocks and the rest. -/
private theorem takeTriples_flatMap (rest : List E2store.Record)
    -- The records after the blocks take no block.
    (hrest : takeTriples rest = ([], rest)) :
    -- The statement holds for every list `ts` of record triples.
    ∀ ts : List (E2store.Record × E2store.Record × E2store.Record),
      -- Each triple has the types of a header with its proof, a body and receipts.
      (∀ t ∈ ts, t.1.type = COMPRESSED_HEADER_WITH_PROOF ∧ t.2.1.type = COMPRESSED_BODY ∧
        t.2.2.type = COMPRESSED_RECEIPTS) →
      -- The records of the triples, then those, give the triples and the rest.
      takeTriples (ts.flatMap tripleList ++ rest) = (ts, rest)
  | [], _ => by simpa using hrest
  | t :: ts, ht => by
    obtain ⟨a, b, c⟩ := t
    rw [List.flatMap_cons]
    simp only [tripleList, List.cons_append, List.nil_append]
    rw [takeTriples_cons, ite_eq_left (ht (a, b, c) (by simp)),
      takeTriples_flatMap rest hrest ts fun t h => ht t (by simp [h])]

/-- A block read from its records has the decompressed parts of those records. -/
private theorem readE2hsBlock_parts {start i : Nat}
    {records : E2store.Record × E2store.Record × E2store.Record}
    {block : E2hsBlock} {parent : Base.Hash32}
    -- The three records read as a block.
    (h : readE2hsBlock start i records = .ok (block, parent)) :
    -- The header record decompresses to some bytes.
    ∃ (data : ByteArray) (withProof : HeaderWithProof),
      Networking.Snappy.decodeFrames records.1.data = .ok data ∧
        -- Those bytes are the SSZ of a header with its proof.
        Ssz.SszType.decode data = .ok withProof ∧
        -- Its header is the header of the block.
        withProof.header.data = block.header.data ∧
        -- Its proof is the proof of the block.
        withProof.proof.data = block.proof.data ∧
      -- The body record decompresses to the body.
      Networking.Snappy.decodeFrames records.2.1.data = .ok block.body ∧
      -- The receipts record decompresses to the receipts.
      Networking.Snappy.decodeFrames records.2.2.data = .ok block.receipts := by
  obtain ⟨hr, b, r⟩ := records
  unfold readE2hsBlock at h
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
  repeat (first | (split at h <;> try cases h))
  rename_i _ data hd _ withProof hw _ body hb _ receipts hrc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨data, withProof, Base.mapError_ok_iff.mp hd, Base.mapError_ok_iff.mp hw, rfl, rfl,
    Base.mapError_ok_iff.mp hb, Base.mapError_ok_iff.mp hrc⟩

/-- A block reads the same from records whose parts decompress to the same bytes. -/
private theorem readE2hsBlock_congr {start i : Nat} {h b r h' b' r' : E2store.Record}
    (hh : Networking.Snappy.decodeFrames h.data = Networking.Snappy.decodeFrames h'.data)
    (hb : Networking.Snappy.decodeFrames b.data = Networking.Snappy.decodeFrames b'.data)
    (hr : Networking.Snappy.decodeFrames r.data = Networking.Snappy.decodeFrames r'.data) :
    readE2hsBlock start i (h, b, r) = readE2hsBlock start i (h', b', r') := by
  unfold readE2hsBlock
  simp only [hh, hb, hr]

/-- The writer makes the records of a block from the SSZ of its header with its proof.

The place of the block is only part of an error, so the condition does not name it. -/
private theorem e2hsBlockRecords_eq_ok_iff {i : Nat} {block : E2hsBlock}
    {recs : List E2store.Record} :
    -- The writer makes the records `recs` of the block exactly when the facts below hold.
    e2hsBlockRecords i block = .ok recs ↔
      -- Some bytes are the SSZ of a header with its proof.
      ∃ (data : ByteArray) (withProof : HeaderWithProof),
        Ssz.SszType.encode withProof = .ok data ∧
          -- Its header is the header of the block.
          withProof.header.data = block.header.data ∧
          -- Its proof is the proof of the block.
          withProof.proof.data = block.proof.data ∧
          -- The records hold those bytes, the body and the receipts, each compressed.
          recs = [⟨COMPRESSED_HEADER_WITH_PROOF, Networking.Snappy.encodeFrames data⟩,
            ⟨COMPRESSED_BODY, Networking.Snappy.encodeFrames block.body⟩,
            ⟨COMPRESSED_RECEIPTS, Networking.Snappy.encodeFrames block.receipts⟩] := by
  unfold e2hsBlockRecords
  constructor
  · intro made
    split at made
    · split at made
      · obtain ⟨data, encoded, made⟩ := Base.bind_ok_iff.mp made
        exact ⟨data, _, Base.mapError_ok_iff.mp encoded, rfl, rfl, (Except.ok.inj made).symm⟩
      · cases made
    · cases made
  · rintro ⟨data, ⟨⟨header, headerFits⟩, ⟨proof, proofFits⟩⟩, encoded, rfl, rfl, rfl⟩
    rw [dite_eq_left headerFits, dite_eq_left proofFits]
    exact Base.bind_ok_iff.mpr ⟨data, Base.mapError_ok_iff.mpr encoded, rfl⟩

/-- The writer makes the records of a block exactly when its header and proof fit their limits. -/
private theorem e2hsBlockRecords_ok_iff {i : Nat} {block : E2hsBlock} :
    (∃ records, e2hsBlockRecords i block = .ok records) ↔
      block.header.size ≤ MAX_HEADER_LENGTH ∧ block.proof.size ≤ MAX_HEADER_PROOF_LENGTH := by
  simp only [e2hsBlockRecords_eq_ok_iff]
  constructor
  · rintro ⟨_, _, withProof, -, header, proof, -⟩
    exact ⟨Nat.le_trans (Nat.le_of_eq (congrArg Array.size header.symm)) withProof.header.bound,
      Nat.le_trans (Nat.le_of_eq (congrArg Array.size proof.symm)) withProof.proof.bound⟩
  · rintro ⟨header, proof⟩
    -- Within the limits, the SSZ stays far below `2^32` bytes, so its 4-byte offsets hold.
    obtain ⟨data, encoded⟩ := Ssz.SszType.serialize_exists_ok_of_maxSize
      (⟨⟨block.header.data, header⟩, ⟨block.proof.data, proof⟩⟩ : HeaderWithProof)
      maxSize_headerWithProof (by decide)
    exact ⟨_, data, _, encoded, rfl, rfl, rfl⟩

/-- The writer makes the records of each block alone, since its place changes no record. -/
private theorem e2hsBlocksRecords_eq_ok_iff_mapM {i : Nat} {blocks : List E2hsBlock}
    {groups : List (List E2store.Record)} :
    e2hsBlocksRecords i blocks = .ok groups ↔ blocks.mapM (e2hsBlockRecords 0) = .ok groups := by
  rw [Base.eq_ok_iff_of_indexed_recursion (step := e2hsBlockRecords) (fun _ => rfl)
      fun _ _ _ => rfl,
    Base.mapM_eq_ok_iff]
  simp only [e2hsBlockRecords_eq_ok_iff]

/-- The writer makes the records of the blocks exactly when each header and proof fits its limit. -/
theorem e2hsBlocksRecords_ok_iff {i : Nat} {blocks : List E2hsBlock} :
    (∃ groups, e2hsBlocksRecords i blocks = .ok groups) ↔
      ∀ block ∈ blocks,
        block.header.size ≤ MAX_HEADER_LENGTH ∧ block.proof.size ≤ MAX_HEADER_PROOF_LENGTH := by
  simp only [e2hsBlocksRecords_eq_ok_iff_mapM, ← e2hsBlockRecords_ok_iff (i := 0)]
  exact ⟨fun ⟨_, made⟩ => Base.mapM_ok_of_mem made, Base.mapM_exists_ok⟩

/-- The records of a block fit e2store exactly when its compressed body and receipts do.

The record of its header with its proof always fits, since that SSZ has at most 3080 bytes. -/
private theorem e2hsBlockRecords_size_lt_iff {i : Nat} {block : E2hsBlock}
    {records : List E2store.Record} (made : e2hsBlockRecords i block = .ok records) :
    (∀ record ∈ records, record.data.size < 2 ^ 32) ↔
      (Networking.Snappy.encodeFrames block.body).size < 2 ^ 32 ∧
        (Networking.Snappy.encodeFrames block.receipts).size < 2 ^ 32 := by
  obtain ⟨data, withProof, encoded, -, -, rfl⟩ := e2hsBlockRecords_eq_ok_iff.mp made
  have small : data.size ≤ 3080 :=
    (Ssz.withinBounds_of_serialize (Ssz.LawfulSszType.fits withProof)
      (Ssz.SszType.serialize_ok_iff.mp encoded)).2 _ maxSize_headerWithProof
  -- The compressed SSZ is at most its uncompressed framing: 18 bytes more in one chunk.
  have compressed := Networking.Proofs.Snappy.FrameEncode.size_encodeFrames_le data
  rw [Networking.Proofs.Snappy.Frame.size_encodeFramesUncompressed] at compressed
  have fits : (Networking.Snappy.encodeFrames data).size < 2 ^ 32 := by omega
  simp only [List.forall_mem_cons, fits, true_and, List.not_mem_nil, false_implies, implies_true,
    and_true]

/-- The records of the blocks fit e2store exactly when each compressed body and receipts fit. -/
private theorem e2hsBlocksRecords_size_lt_iff {i : Nat} {blocks : List E2hsBlock}
    {groups : List (List E2store.Record)} (made : e2hsBlocksRecords i blocks = .ok groups) :
    (∀ record ∈ groups.flatten, record.data.size < 2 ^ 32) ↔
      ∀ block ∈ blocks, (Networking.Snappy.encodeFrames block.body).size < 2 ^ 32 ∧
        (Networking.Snappy.encodeFrames block.receipts).size < 2 ^ 32 := by
  rw [e2hsBlocksRecords_eq_ok_iff_mapM] at made
  constructor
  · intro fits block mem
    obtain ⟨records, inside, one⟩ := Base.exists_mem_of_mapM_ok made mem
    exact (e2hsBlockRecords_size_lt_iff one).mp fun record held =>
      fits record (List.mem_flatten_of_mem inside held)
  · intro fits record mem
    obtain ⟨records, inside, held⟩ := List.mem_flatten.mp mem
    obtain ⟨block, member, one⟩ := Base.mapM_ok_mem made records inside
    exact (e2hsBlockRecords_size_lt_iff one).mpr (fits block member) record held

/-- The e2hs writer succeeds exactly when the first number, each header, proof and record fit. -/
theorem encodeE2hs_ok_iff {e2hs : E2hs} :
    -- The writer gives bytes exactly when the facts below hold.
    (∃ out, encodeE2hs e2hs = .ok out) ↔
      -- The first number fits the 8 bytes of the index.
      e2hs.startingNumber < 2 ^ 64 ∧
      -- Each header and each proof fits the limit of its SSZ list, so the writer makes the records.
      (∀ block ∈ e2hs.blocks,
        block.header.size ≤ MAX_HEADER_LENGTH ∧ block.proof.size ≤ MAX_HEADER_PROOF_LENGTH) ∧
      -- The body and the receipts of each block, compressed, have fewer than `2^32` bytes each.
      (∀ block ∈ e2hs.blocks, (Networking.Snappy.encodeFrames block.body).size < 2 ^ 32 ∧
        (Networking.Snappy.encodeFrames block.receipts).size < 2 ^ 32) ∧
      -- So has the data of each other record.
      (∀ record ∈ e2hs.others, record.data.size < 2 ^ 32) ∧
      -- So has the index: 8 bytes for the first number, for each block and for the count.
      16 + 8 * e2hs.blocks.length < 2 ^ 32 := by
  by_cases start : e2hs.startingNumber < 2 ^ 64
  · simp only [encodeE2hs, start, ↓reduceIte, true_and, Base.bind_ok_iff, Base.mapError_ok_iff,
      E2store.encode_eq_ok_iff, ← e2hsBlocksRecords_ok_iff (i := 0)]
    -- For the records of the blocks, the size of each record of the file is one of those sizes.
    have sizes {groups : List (List E2store.Record)}
        (made : e2hsBlocksRecords 0 e2hs.blocks = .ok groups) :
        (∀ record ∈ (⟨E2store.VERSION, .empty⟩ :: groups.flatten) ++ e2hs.others ++
          [⟨BLOCK_INDEX, E2store.encodeIndex ⟨e2hs.startingNumber, e2hsOffsets groups⟩⟩],
          record.data.size < 2 ^ 32) ↔
        (∀ block ∈ e2hs.blocks, (Networking.Snappy.encodeFrames block.body).size < 2 ^ 32 ∧
          (Networking.Snappy.encodeFrames block.receipts).size < 2 ^ 32) ∧
        (∀ record ∈ e2hs.others, record.data.size < 2 ^ 32) ∧
        16 + 8 * e2hs.blocks.length < 2 ^ 32 := by
      -- The index has one offset per block.
      have count : (e2hsOffsets groups).length = e2hs.blocks.length := by
        rw [e2hsOffsets, List.length_map, E2store.length_groupStarts,
          Base.mapM_ok_length (e2hsBlocksRecords_eq_ok_iff_mapM.mp made)]
      simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append,
        e2hsBlocksRecords_size_lt_iff made, E2store.size_encodeIndex, count, and_assoc]
      -- The Version record has no data.
      simp
    constructor
    · rintro ⟨_, groups, made, fits, -⟩
      exact ⟨⟨groups, made⟩, (sizes made).mp fits⟩
    · rintro ⟨⟨groups, made⟩, fits⟩
      exact ⟨_, groups, made, (sizes made).mpr fits, rfl⟩
  · simp [encodeE2hs, start, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The block that the writer made of a read block reads back as that block. -/
private theorem readE2hsBlock_of_write {start i : Nat} {h b r : E2store.Record}
    {block : E2hsBlock} {parent : Base.Hash32} {data : ByteArray} {wp : HeaderWithProof}
    -- The three records read as a block.
    (hr : readE2hsBlock start i (h, b, r) = .ok (block, parent))
    -- Some bytes are the SSZ of a header with its proof.
    (henc : Ssz.SszType.encode wp = .ok data)
    -- Its header is the header of the block.
    (hh : wp.header.data = block.header.data)
    -- Its proof is the proof of the block.
    (hp : wp.proof.data = block.proof.data) :
    -- The records of those bytes, the body and the receipts, compressed, read as the same block.
    readE2hsBlock start i
      (⟨COMPRESSED_HEADER_WITH_PROOF, Networking.Snappy.encodeFrames data⟩,
        ⟨COMPRESSED_BODY, Networking.Snappy.encodeFrames block.body⟩,
        ⟨COMPRESSED_RECEIPTS, Networking.Snappy.encodeFrames block.receipts⟩) =
      .ok (block, parent) := by
  obtain ⟨d, wp0, hd, hdec, hh0, hp0, hb, hrc⟩ := readE2hsBlock_parts hr
  -- The writer's header with its proof is the one that was read.
  have hwp : wp = wp0 := by
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := wp
    obtain ⟨⟨a0, ha0⟩, ⟨c0, hc0⟩⟩ := wp0
    simp only at hh hp hh0 hp0
    simp [hh.trans hh0.symm, hp.trans hp0.symm]
  subst hwp
  have hdd : d = data := by
    have := Ssz.SszType.serialize_deserialize hdec
    rw [Ssz.SszType.serialize] at this
    exact Except.ok.inj (this.symm.trans henc)
  subst hdd
  rw [← readE2hsBlock_congr (h' := ⟨COMPRESSED_HEADER_WITH_PROOF, Networking.Snappy.encodeFrames d⟩)
    (b' := ⟨COMPRESSED_BODY, Networking.Snappy.encodeFrames block.body⟩)
    (r' := ⟨COMPRESSED_RECEIPTS, Networking.Snappy.encodeFrames block.receipts⟩)]
  · exact hr
  all_goals
    simp only [Networking.Proofs.Snappy.FrameEncode.decodeFrames_encodeFrames]
    assumption

/-- Reading blocks reads on from the first block if it passes its check. -/
private theorem readE2hsBlocks_cons_of {start i : Nat} {before : Option Base.Hash32}
    {r : E2store.Record × E2store.Record × E2store.Record}
    {rest : List (E2store.Record × E2store.Record × E2store.Record)}
    {block : E2hsBlock} {parent : Base.Hash32} {bs : List E2hsBlock}
    -- The first three records read as block `i`, with the parent hash in its header.
    (hr : readE2hsBlock start i r = .ok (block, parent))
    -- The parent hash is the hash of the block before, if there is one.
    (hlink : ∀ hash, before = some hash → parent = hash)
    -- The rest read as the blocks after it, with the hash of its header as the one before.
    (hbs : readE2hsBlocks start (i + 1) (some (Cryptography.Hash.Keccak.keccak256 block.header))
      rest = .ok bs) :
    -- All the records read as that block, then those.
    readE2hsBlocks start i before (r :: rest) = .ok (block :: bs) := by
  rw [readE2hsBlocks]
  simp only [hr, bind, Except.bind, hbs]
  rcases before with _ | hash
  · rfl
  · simp [hlink hash rfl, pure, Except.pure]

/-- The written records of read blocks are triples that read back as those blocks. -/
private theorem e2hsBlocksRecords_spec {start : Nat}
    {ts0 : List (E2store.Record × E2store.Record × E2store.Record)} {blocks : List E2hsBlock} :
    -- The statement holds for every first place `i`, hash `before` and record lists `recs`.
    ∀ {i : Nat} {before : Option Base.Hash32} {recs : List (List E2store.Record)},
      -- Some triples of records read as the blocks.
      readE2hsBlocks start i before ts0 = .ok blocks →
      -- The writer makes records of the blocks.
      e2hsBlocksRecords i blocks = .ok recs →
        -- Those records are the lists of some triples.
        ∃ ts : List (E2store.Record × E2store.Record × E2store.Record),
          recs = ts.map tripleList ∧
          -- The triples read as the same blocks.
          readE2hsBlocks start i before ts = .ok blocks ∧
          -- There is one triple per block.
          ts.length = blocks.length ∧
          -- Each triple has the types of a header with its proof, a body and receipts.
          ∀ t ∈ ts, t.1.type = COMPRESSED_HEADER_WITH_PROOF ∧ t.2.1.type = COMPRESSED_BODY ∧
            t.2.2.type = COMPRESSED_RECEIPTS := by
  induction ts0 generalizing blocks with
  | nil =>
    intro i before recs h hw
    rw [readE2hsBlocks] at h
    cases h
    simp only [e2hsBlocksRecords, Except.ok.injEq] at hw
    subst hw
    exact ⟨[], rfl, rfl, rfl, by simp⟩
  | cons r rest ih =>
    intro i before recs h hw
    obtain ⟨block, parent, bs, hr, hlink, hbs, rfl⟩ := readE2hsBlocks_link h
    simp only [e2hsBlocksRecords, bind, Except.bind] at hw
    rcases hbr : e2hsBlockRecords i block with e | rb
    · simp [hbr] at hw
    rcases hrs : e2hsBlocksRecords (i + 1) bs with e | rbs
    · simp [hbr, hrs] at hw
    simp only [hbr, hrs, pure, Except.pure, Except.ok.injEq] at hw
    subst hw
    obtain ⟨ts, hrecs, hread, hlen, htypes⟩ := ih hbs hrs
    obtain ⟨data, wp, henc, hh, hp, rfl⟩ := e2hsBlockRecords_eq_ok_iff.mp hbr
    obtain ⟨h0, b0, r0⟩ := r
    refine ⟨(⟨COMPRESSED_HEADER_WITH_PROOF, Networking.Snappy.encodeFrames data⟩,
      ⟨COMPRESSED_BODY, Networking.Snappy.encodeFrames block.body⟩,
      ⟨COMPRESSED_RECEIPTS, Networking.Snappy.encodeFrames block.receipts⟩) :: ts,
      by simp [tripleList, hrecs], ?_, by simp [hlen], ?_⟩
    · exact readE2hsBlocks_cons_of (readE2hsBlock_of_write hr henc hh hp) hlink hread
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨rfl, rfl, rfl⟩
      · exact htypes t ht

/-- Contents that the reader read, written again, read back with the offsets of the writer. -/
theorem decodeE2hs_encodeE2hs {bytes out : ByteArray} {e2hs : E2hs}
    {groups : List (List E2store.Record)}
    -- The reader read the contents from the bytes.
    (decoded : decodeE2hs bytes = .ok e2hs)
    -- The writer writes them as `out`.
    (written : encodeE2hs e2hs = .ok out)
    -- The writer makes the records `groups` of the blocks.
    (records : e2hsBlocksRecords 0 e2hs.blocks = .ok groups)
    -- The written file has fewer than `2^63` bytes, so each offset fits in 8 signed bytes.
    (fits : out.size < 2 ^ 63) :
    -- The written bytes read back with the same contents and the offsets of those records.
    decodeE2hs out = .ok { e2hs with offsets := e2hsOffsets groups } := by
  obtain ⟨tuples, hrb0⟩ := decodeE2hs_readBlocks decoded
  have hstart := decodeE2hs_startingNumber_lt decoded
  have hothers := fun r => decodeE2hs_others decoded (record := r)
  obtain ⟨hlen, hmod, -⟩ := decodeE2hs_blocks_length decoded
  unfold encodeE2hs e2hsOffsets at written
  simp only [hstart, ↓reduceIte, records, bind, Except.bind] at written
  obtain ⟨ts, hrecs, hrb, htl, htypes⟩ := e2hsBlocksRecords_spec hrb0 records
  subst hrecs
  generalize hidx : E2store.encodeIndex _ = idxData at written
  obtain ⟨hsizes, hout⟩ := E2store.encode_eq_ok_iff.mp (Base.mapError_ok_iff.mp written)
  generalize hfront : (⟨E2store.VERSION, .empty⟩ :: (ts.map tripleList).flatten) ++ e2hs.others =
    front at hidx hsizes hout written
  -- The size of the written bytes: the records before the index, then the index record.
  have hsize : out.size = E2store.encodedSize front + 8 + idxData.size := by
    rw [E2store.size_of_encode_eq_ok (Base.mapError_ok_iff.mp written)]
    simp only [E2store.encodedSize_append, E2store.encodedSize_cons, E2store.encodedSize_nil]
    omega
  have hgroups : ∀ g ∈ ts.map tripleList, g.length = 3 := by
    intro g hg
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hg
    rfl
  have hfsum : 8 + E2store.encodedSize (ts.map tripleList).flatten ≤
      E2store.encodedSize front := by
    rw [← hfront]
    simp only [List.cons_append, E2store.encodedSize_cons, E2store.encodedSize_append]
    omega
  -- Each offset of the index lies in the range of 8 signed bytes.
  have hrange : ∀ offset ∈ ((E2store.groupStarts 8 (ts.map tripleList)).map
      fun (start : Nat) => (start : Int)), -2 ^ 63 ≤ offset ∧ offset < 2 ^ 63 := by
    intro offset hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    have h1 := E2store.le_of_mem_groupStarts _ 8 s hs
    omega
  have hlen' : e2hs.blocks.length = 8192 := hlen
  have hread := E2store.readIndex_encodeIndex
    (index := ⟨e2hs.startingNumber, (E2store.groupStarts 8 (ts.map tripleList)).map
      fun (start : Nat) => (start : Int)⟩)
    hstart (by simp [E2store.length_groupStarts]; omega) hrange
  rw [hidx] at hread
  obtain ⟨idxRec, hidxRec⟩ : ∃ r : E2store.Record, r = ⟨BLOCK_INDEX, idxData⟩ := ⟨_, rfl⟩
  rw [← hidxRec] at hsizes hout written
  have hfront' : front = ⟨E2store.VERSION, .empty⟩ :: (ts.flatMap tripleList ++ e2hs.others) := by
    rw [← hfront, List.flatMap_def]
    simp
  have hdec := E2store.decode_encode (Base.mapError_ok_iff.mp written)
  -- The others take no type of the e2hs document, so no block, and not a Version record.
  have hhead : ∀ r ∈ (e2hs.others ++ [idxRec]).head?, r.type ≠ COMPRESSED_HEADER_WITH_PROOF := by
    intro r hr
    cases ho : e2hs.others with
    | nil =>
      rw [ho] at hr
      simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hr
      subst hr
      rw [hidxRec]
      exact (by decide : BLOCK_INDEX ≠ COMPRESSED_HEADER_WITH_PROOF)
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
      rcases hr with hv | (⟨t, ht', hr⟩ | ho) | hi
      · simp [hv]
      · obtain ⟨h1, h2, h3⟩ := htypes t ht'
        simp only [tripleList, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [h1] at ht; exact absurd ht (by decide)
        · rw [h2] at ht; exact absurd ht (by decide)
        · rw [h3] at ht; exact absurd ht (by decide)
      · have := hothers r ho
        rw [ht] at this
        exact absurd (by decide) this
      · rw [hi, hidxRec] at ht
        exact absurd ht (by decide : BLOCK_INDEX ≠ E2store.VERSION)
  have htake : takeTriples ((front ++ [idxRec]).drop 1) = (ts, e2hs.others ++ [idxRec]) := by
    rw [hfront']
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
    rw [takeTriples_flatMap _ (takeTriples_stop hhead) ts htypes]
  have hsplit : E2store.splitLast (e2hs.others ++ [idxRec]) = some (e2hs.others, idxRec) :=
    E2store.splitLast_eq_some_iff.mpr rfl
  generalize hoffs : (E2store.groupStarts 8 (ts.map tripleList)).map
      (fun (start : Nat) => (start : Int)) = offs at hread hrange
  -- The offsets that the reader finds are those of the writer.
  have hoffsEq : e2hsOffsets (ts.map tripleList) = offs := by
    rw [← hoffs]
    rfl
  rw [hoffsEq]
  unfold decodeE2hs
  rw [hfile]
  simp only [Except.mapError, bind, Except.bind, htake, hsplit]
  have htr : idxRec.type = BLOCK_INDEX := by rw [hidxRec]
  have hfind : e2hs.others.find? (fun x => E2HS_TYPES.contains x.type) = none :=
    List.find?_eq_none.mpr fun o ho => by simpa using hothers o ho
  have hdata : idxRec.data = idxData := by rw [hidxRec]
  have htlen : ts.length = E2HS_BLOCKS := by omega
  rw [hdata]
  simp only [hfind, htr, hread, htlen, hrb, ↓reduceIte]
  -- Each block takes three records, after the Version record.
  have hcheck : (List.range E2HS_BLOCKS).find? (fun i =>
      decide (offs.toArray.getD i 0 ≠
        ((E2store.recordStarts 0 (front ++ [idxRec])).toArray.getD (1 + 3 * i) 0 : Nat))) =
        none := by
    refine List.find?_eq_none.mpr fun i hi => ?_
    have hi' : i < e2hs.blocks.length := by have := List.mem_range.mp hi; omega
    have e1 : (E2store.recordStarts 0 (front ++ [idxRec])).toArray.getD (1 + 3 * i) 0 =
        (E2store.groupStarts 8 (ts.map tripleList))[i]?.getD 0 := by
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      rw [hfront', List.cons_append, E2store.recordStarts_cons, List.append_assoc,
        List.flatMap_def, E2store.getElem?_groupStarts (by decide) (e2hs.others ++ [idxRec]) _
          hgroups 8 i (by simpa [htl] using hi'), Nat.add_comm 1, List.getElem?_cons_succ]
      rfl
    obtain ⟨s, hs⟩ : ∃ s, (E2store.groupStarts 8 (ts.map tripleList))[i]? = some s := by
      refine Option.isSome_iff_exists.mp ?_
      simp [E2store.length_groupStarts, htl, hi']
    have e2 : offs.toArray.getD i 0 = (s : Int) := by
      rw [← hoffs]
      simp [Array.getD_eq_getD_getElem?, List.getElem?_map, hs]
    rw [e1, hs]
    simp [e2]
  have hoffLen : offs.length = E2HS_BLOCKS := by
    rw [← hoffs]; simp [E2store.length_groupStarts, htlen]
  rw [ite_eq_left hoffLen, ite_eq_left hmod, hcheck]
  rfl

end EthLib.Execution.History
