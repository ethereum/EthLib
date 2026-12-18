module

public import EthLib.Execution.History.E2hs
public import EthLib.Execution.Proofs.History.Era1
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the block index and the chain of an e2hs file

An accepted file holds 8192 blocks, from a multiple of 8192.

Its index finds the header record of each block, counted from the start of the file.

That record holds the header of the block, with its proof.

The blocks of an accepted file form a chain:

- their headers carry the numbers from the first number of the index on;
- each block after the first names the hash of the header before as its parent.
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Serialization

/-- Two errors with one code come from one constructor. -/
theorem E2hsError.code_injective (e₁ e₂ : E2hsError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective E2hsError.code

/-- The loop after some blocks ends with those blocks in front of the blocks it takes alone. -/
theorem takeTriples_go (rs : List E2store.Record)
    (blocks : Array (E2store.Record × E2store.Record × E2store.Record)) :
    takeTriples.go rs blocks = (blocks.toList ++ (takeTriples rs).1, (takeTriples rs).2) := by
  match rs with
  | h :: b :: r :: rest =>
    by_cases hc : h.type = COMPRESSED_HEADER_WITH_PROOF ∧ b.type = COMPRESSED_BODY ∧
        r.type = COMPRESSED_RECEIPTS
    · rw [takeTriples, takeTriples.go, takeTriples.go, ite_eq_left hc, ite_eq_left hc,
        takeTriples_go rest, takeTriples_go rest]
      simp
    · rw [takeTriples, takeTriples.go, takeTriples.go, ite_eq_right hc, ite_eq_right hc]
      simp
  | [] | [_] | [_, _] => simp [takeTriples, takeTriples.go]

/-- Three records of a block in order are taken as a block, before the blocks after them.

Records out of that order end the blocks. -/
theorem takeTriples_cons (h b r : E2store.Record) (rest : List E2store.Record) :
    takeTriples (h :: b :: r :: rest) =
      if h.type = COMPRESSED_HEADER_WITH_PROOF ∧ b.type = COMPRESSED_BODY ∧
          r.type = COMPRESSED_RECEIPTS then
        ((h, b, r) :: (takeTriples rest).1, (takeTriples rest).2)
      else ([], h :: b :: r :: rest) := by
  rw [takeTriples, takeTriples.go]
  split
  · rw [takeTriples_go]
    rfl
  · rfl

/-- The header record of each block taken sits at three times its place among the records. -/
private theorem takeTriples_spec (rs : List E2store.Record) :
    ∀ i (hi : i < (takeTriples rs).1.length), ∃ hk : 3 * i < rs.length,
      rs[3 * i] = ((takeTriples rs).1[i]).1 ∧
        ((takeTriples rs).1[i]).1.type = COMPRESSED_HEADER_WITH_PROOF := by
  match rs with
  | h :: b :: r :: rest =>
    have ihi := takeTriples_spec rest
    by_cases hc : h.type = COMPRESSED_HEADER_WITH_PROOF ∧ b.type = COMPRESSED_BODY ∧
        r.type = COMPRESSED_RECEIPTS
    · have e : takeTriples (h :: b :: r :: rest) =
          ((h, b, r) :: (takeTriples rest).1, (takeTriples rest).2) := by
        rw [takeTriples_cons, ite_eq_left hc]
      rw [e]
      intro i hi
      cases i with
      | zero => exact ⟨by simp, rfl, hc.1⟩
      | succ i =>
        obtain ⟨hk, h1, h2⟩ := ihi i (by simpa using hi)
        refine ⟨by simp; omega, ?_, h2⟩
        simpa [Nat.mul_add] using h1
    · rw [takeTriples_cons, ite_eq_right hc]
      exact fun i hi => absurd hi (Nat.not_lt_zero _)
  | [] | [_] | [_, _] =>
    exact fun i hi => absurd hi (Nat.not_lt_zero _)

/-- A block read from its three records comes from the header with proof of its first record. -/
private theorem readE2hsBlock_spec {start i : Nat}
    -- These are the three records, the block read from them and its parent hash.
    {records : E2store.Record × E2store.Record × E2store.Record}
    {block : E2hsBlock} {parent : Base.Hash32}
    -- The three records read as block `i`, with the parent hash `parent`.
    (h : readE2hsBlock start i records = .ok (block, parent)) :
    -- The first record decompresses to the bytes `data`.
    (∃ (data : ByteArray) (withProof : HeaderWithProof),
      Networking.Snappy.decodeFrames records.1.data = .ok data ∧
        -- Those bytes are the SSZ of a header with its proof.
        Ssz.SszType.decode data = .ok withProof ∧
        -- The header of the block is that header.
        withProof.header.data = block.header.data ∧
        -- The proof of the block is that proof.
        withProof.proof.data = block.proof.data) ∧
    -- The header of the block decodes to one RLP item.
    ∃ item, Rlp.decode block.header = .ok item ∧
      -- Its number is the first number plus `i`.
      Execution.Network.headerNumber item = .ok (start + i) ∧
      -- Its parent hash is `parent`.
      Execution.Network.headerParent item = .ok parent := by
  obtain ⟨hr, b, r⟩ := records
  unfold readE2hsBlock at h
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
  repeat (first | (split at h <;> try cases h))
  rename_i _ data hd _ withProof hw _ _ _ _ _ _ _ item hi _ _ _ _ _ _ _ n hn hnum _ hp
  exact ⟨⟨data, withProof, Base.mapError_ok_iff.mp hd, Base.mapError_ok_iff.mp hw, rfl, rfl⟩,
    item, Base.mapError_ok_iff.mp hi, hnum ▸ Base.mapError_ok_iff.mp hn,
    Base.mapError_ok_iff.mp hp⟩

/-- The body and receipts records of each block taken follow its header record. -/
private theorem takeTriples_parts (rs : List E2store.Record) :
    ∀ i (hi : i < (takeTriples rs).1.length), ∃ hk : 3 * i + 2 < rs.length,
      rs[3 * i + 1] = ((takeTriples rs).1[i]).2.1 ∧
        ((takeTriples rs).1[i]).2.1.type = COMPRESSED_BODY ∧
        rs[3 * i + 2] = ((takeTriples rs).1[i]).2.2 ∧
        ((takeTriples rs).1[i]).2.2.type = COMPRESSED_RECEIPTS := by
  match rs with
  | h :: b :: r :: rest =>
    have ihi := takeTriples_parts rest
    by_cases hc : h.type = COMPRESSED_HEADER_WITH_PROOF ∧ b.type = COMPRESSED_BODY ∧
        r.type = COMPRESSED_RECEIPTS
    · have e : takeTriples (h :: b :: r :: rest) =
          ((h, b, r) :: (takeTriples rest).1, (takeTriples rest).2) := by
        rw [takeTriples_cons, ite_eq_left hc]
      rw [e]
      intro i hi
      cases i with
      | zero => exact ⟨by simp, rfl, hc.2.1, rfl, hc.2.2⟩
      | succ i =>
        obtain ⟨hk, h1, h2, h3, h4⟩ := ihi i (by simpa using hi)
        refine ⟨by simp; omega, ?_, h2, ?_, h4⟩
        · simpa [Nat.mul_add, Nat.add_right_comm] using h1
        · simpa [Nat.mul_add, Nat.add_right_comm] using h3
    · rw [takeTriples_cons, ite_eq_right hc]
      exact fun i hi => absurd hi (Nat.not_lt_zero _)
  | [] | [_] | [_, _] =>
    exact fun i hi => absurd hi (Nat.not_lt_zero _)

/-- A record starts right after the header and the data of the record before. -/
private theorem recordStarts_succ (pos : Nat) (records : List E2store.Record) (k : Nat)
    (hk : k + 1 < records.length) :
    (E2store.recordStarts pos records).getD (k + 1) 0 =
      (E2store.recordStarts pos records).getD k 0 + 8 + records[k].data.size := by
  induction records generalizing pos k with
  | nil => simp at hk
  | cons r rs ih =>
    cases k with
    | zero =>
      cases rs with
      | nil => simp at hk
      | cons r' rs' => simp [E2store.recordStarts_cons]
    | succ k =>
      rw [E2store.recordStarts_cons, List.getD_cons_succ, List.getD_cons_succ,
        ih _ k (by simpa using hk), List.getElem_cons_succ]

/-- A block read from its three records has the decompressed body and receipts records. -/
private theorem readE2hsBlock_parts {start i : Nat}
    -- These are the three records, the block read from them and its parent hash.
    {records : E2store.Record × E2store.Record × E2store.Record}
    {block : E2hsBlock} {parent : Base.Hash32}
    -- The three records read as block `i`, with the parent hash `parent`.
    (h : readE2hsBlock start i records = .ok (block, parent)) :
    -- The second record decompresses to the body of the block.
    Networking.Snappy.decodeFrames records.2.1.data = .ok block.body ∧
      -- The third record decompresses to the receipts of the block.
      Networking.Snappy.decodeFrames records.2.2.data = .ok block.receipts ∧
      -- The body is one RLP item.
      (∃ item, Rlp.decode block.body = .ok item) ∧
      -- The receipts are one RLP item.
      (∃ item, Rlp.decode block.receipts = .ok item) := by
  obtain ⟨hr, b, r⟩ := records
  unfold readE2hsBlock at h
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
  repeat (first | (split at h <;> try cases h))
  rename_i _ _ _ _ _ _ _ body hb _ receipts hrc _ _ _ _ _ hdb _ _ hdr _ _ _ _ _ _
  refine ⟨Base.mapError_ok_iff.mp hb, Base.mapError_ok_iff.mp hrc, ?_, ?_⟩
  · revert hdb
    cases Rlp.decode body <;> simp [discard, Functor.mapConst, Except.map]
  · revert hdr
    cases Rlp.decode receipts <;> simp [discard, Functor.mapConst, Except.map]

/-- Reading blocks reads the first block, checks it against the block before, then reads on. -/
theorem readE2hsBlocks_link {start i : Nat} {before : Option Base.Hash32}
    -- These are the first three records, the triples after them, and the blocks.
    {r : E2store.Record × E2store.Record × E2store.Record}
    {rest : List (E2store.Record × E2store.Record × E2store.Record)}
    {blocks : List E2hsBlock}
    -- The blocks read from the first three records and the rest after them.
    (h : readE2hsBlocks start i before (r :: rest) = .ok blocks) :
    -- The first three records read as block `i`, with the parent hash in its header.
    ∃ block parent bs, readE2hsBlock start i r = .ok (block, parent) ∧
      -- The parent hash is the hash of the block before, if there is one.
      (∀ hash, before = some hash → parent = hash) ∧
      -- The rest read as the blocks after it, with the hash of its header as the one before.
      readE2hsBlocks start (i + 1) (some (Cryptography.Hash.Keccak.keccak256 block.header))
        rest = .ok bs ∧
      -- The blocks are that block, then those.
      blocks = block :: bs := by
  rw [readE2hsBlocks] at h
  rcases hr : readE2hsBlock start i r with e | ⟨block, parent⟩
  · simp [hr, bind, Except.bind] at h
  simp only [hr, bind, Except.bind] at h
  rcases hb : readE2hsBlocks start (i + 1)
      (some (Cryptography.Hash.Keccak.keccak256 block.header)) rest with e | bs
  · rcases before with _ | hash <;> simp [hb] at h
    repeat' split at h <;> simp_all
  · refine ⟨block, parent, bs, rfl, ?_, hb, ?_⟩ <;>
      rcases before with _ | hash <;> simp [hb] at h
    all_goals (repeat' split at h) <;> simp_all [pure, Except.pure]

/-- Reading blocks gives one block per triple, from the header with proof of its first record. -/
private theorem readE2hsBlocks_spec {start i : Nat} {before : Option Base.Hash32}
    -- These are the triples of records and the blocks read from them.
    {ts : List (E2store.Record × E2store.Record × E2store.Record)}
    {blocks : List E2hsBlock}
    -- The triples read as the blocks, from block `i` on.
    (h : readE2hsBlocks start i before ts = .ok blocks) :
    -- There are as many blocks as triples.
    blocks.length = ts.length ∧
      -- The facts below hold for each place `k` of a block and of a triple.
      ∀ k (hk : k < blocks.length) (hk' : k < ts.length),
      -- The first record of triple `k` decompresses to the bytes `data`.
      ∃ (data : ByteArray) (withProof : HeaderWithProof),
        Networking.Snappy.decodeFrames (ts[k]).1.data = .ok data ∧
          -- Those bytes are the SSZ of a header with its proof.
          Ssz.SszType.decode data = .ok withProof ∧
          -- The header of block `k` is that header.
          withProof.header.data = blocks[k].header.data ∧
          -- The proof of block `k` is that proof.
          withProof.proof.data = blocks[k].proof.data := by
  induction ts generalizing i before blocks with
  | nil =>
    rw [readE2hsBlocks] at h
    cases h
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons r rest ih =>
    obtain ⟨block, _, bs, hr, -, hbs, rfl⟩ := readE2hsBlocks_link h
    obtain ⟨hl, hk⟩ := ih hbs
    refine ⟨by simp [hl], fun k hk1 hk2 => ?_⟩
    cases k with
    | zero => exact (readE2hsBlock_spec hr).1
    | succ k => exact hk k (by simpa using hk1) (by simpa using hk2)

/-- Reading blocks gives one block per triple, with the decompressed body and receipts. -/
private theorem readE2hsBlocks_parts {start i : Nat} {before : Option Base.Hash32}
    -- These are the triples of records and the blocks read from them.
    {ts : List (E2store.Record × E2store.Record × E2store.Record)}
    {blocks : List E2hsBlock}
    -- The triples read as the blocks, from block `i` on.
    (h : readE2hsBlocks start i before ts = .ok blocks) :
    -- The parts below hold for each place `k` of a block and of a triple.
    ∀ k (hk : k < blocks.length) (hk' : k < ts.length),
      -- The second record of triple `k` decompresses to the body of block `k`.
      Networking.Snappy.decodeFrames (ts[k]).2.1.data = .ok blocks[k].body ∧
        -- The third record of triple `k` decompresses to the receipts of block `k`.
        Networking.Snappy.decodeFrames (ts[k]).2.2.data = .ok blocks[k].receipts ∧
        -- The body is one RLP item.
        (∃ item, Rlp.decode blocks[k].body = .ok item) ∧
        -- The receipts are one RLP item.
        (∃ item, Rlp.decode blocks[k].receipts = .ok item) := by
  induction ts generalizing i before blocks with
  | nil => exact fun k _ hk' => absurd hk' (Nat.not_lt_zero _)
  | cons r rest ih =>
    obtain ⟨block, _, bs, hr, -, hbs, rfl⟩ := readE2hsBlocks_link h
    intro k hk1 hk2
    cases k with
    | zero => exact readE2hsBlock_parts hr
    | succ k => exact ih hbs k (by simpa using hk1) (by simpa using hk2)

/-- Read blocks form a chain from the block before them. -/
private theorem readE2hsBlocks_chain {start i : Nat} {before : Option Base.Hash32}
    -- These are the triples of records and the blocks read from them.
    {ts : List (E2store.Record × E2store.Record × E2store.Record)}
    {blocks : List E2hsBlock}
    -- The triples read as the blocks, from block `i` on.
    (h : readE2hsBlocks start i before ts = .ok blocks)
    -- The place `k` is that of a block.
    {k : Nat} (hk : k < blocks.length) :
    -- The header of block `k` decodes to one RLP item.
    ∃ item, Rlp.decode blocks[k].header = .ok item ∧
      -- Its number is the first number plus `i + k`.
      Execution.Network.headerNumber item = .ok (start + (i + k)) ∧
      -- When there is a block before, the first block names its hash as its parent.
      (k = 0 → ∀ hash, before = some hash → Execution.Network.headerParent item = .ok hash) ∧
      -- Each later block names the Keccak-256 hash of the header before as its parent.
      ∀ j (hj : k = j + 1), Execution.Network.headerParent item =
        .ok (Cryptography.Hash.Keccak.keccak256 (blocks[j]'(by omega)).header) := by
  induction ts generalizing i before blocks k with
  | nil =>
    rw [readE2hsBlocks] at h
    cases h
    exact absurd hk (Nat.not_lt_zero _)
  | cons r rest ih =>
    obtain ⟨block, parent, bs, hr, hs, hbs, rfl⟩ := readE2hsBlocks_link h
    cases k with
    | zero =>
      obtain ⟨-, item, hi, hnum, hp⟩ := readE2hsBlock_spec hr
      refine ⟨item, hi, by simpa using hnum, fun _ hash hb => ?_, fun j hj => absurd hj (by omega)⟩
      rw [hp, hs hash hb]
    | succ k =>
      obtain ⟨item, hi, hnum, h0, hj⟩ := ih hbs (k := k) (by simpa using hk)
      refine ⟨item, hi, ?_, fun h => absurd h (by omega), fun j hj' => ?_⟩
      · rw [hnum]
        congr 2
        omega
      cases j with
      | zero => exact h0 (by omega) _ rfl
      | succ j => exact hj j (by omega)

/-- What an accepted file passed on its way: its records, its index and its blocks. -/
private theorem decodeE2hs_facts {bytes : ByteArray} {e2hs : E2hs}
    -- The reader accepts the bytes as the file.
    (h : decodeE2hs bytes = .ok e2hs) :
    -- The file has records and an index.
    ∃ (records : List E2store.Record) (index : E2store.Index),
      -- The bytes split into those records.
      E2store.decode bytes = .ok records ∧
      -- After the Version record, the records give 8192 blocks of three records.
      (takeTriples (records.drop 1)).1.length = E2HS_BLOCKS ∧
      -- The index has one offset per block.
      index.offsets.length = (takeTriples (records.drop 1)).1.length ∧
      -- The first number is a multiple of 8192.
      index.startingNumber % E2HS_BLOCKS = 0 ∧
      -- The offset of each block is the start of its header record in the file.
      (∀ i < (takeTriples (records.drop 1)).1.length,
        index.offsets.getD i 0 = ((E2store.recordStarts 0 records).getD (1 + 3 * i) 0 : Nat)) ∧
      -- The blocks of the file read, as a chain, from those records.
      readE2hsBlocks index.startingNumber 0 none (takeTriples (records.drop 1)).1 =
        .ok e2hs.blocks ∧
      -- The file has the offsets of the index.
      e2hs.offsets = index.offsets ∧
      -- The file has the first number of the index.
      e2hs.startingNumber = index.startingNumber ∧
      -- No other record has a type of the e2hs document.
      (∀ r ∈ e2hs.others, r.type ∉ E2HS_TYPES) ∧
      -- The first number is below `2^64`.
      index.startingNumber < 2 ^ 64 := by
  unfold decodeE2hs at h
  rcases hf : E2store.decodeFile bytes with e | records
  · simp [hf, Except.mapError, bind, Except.bind] at h
  simp only [hf, Except.mapError, bind, Except.bind] at h
  generalize hT : takeTriples (List.drop 1 records) = T at h ⊢
  obtain ⟨triples, after⟩ := T
  rcases hs : E2store.splitLast after with _ | ⟨others, idx⟩
  · simp [hs, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hs] at h
  by_cases hidx : idx.type = BLOCK_INDEX
  rotate_left
  · simp [hidx, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_left hidx] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hfind
  by_cases hlen : triples.length = E2HS_BLOCKS
  rotate_left
  · simp [hlen, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_left hlen] at h
  rcases hi : E2store.readIndex idx.data with e | index
  · simp [hi] at h
  simp only [hi] at h
  by_cases hol : index.offsets.length = triples.length
  rotate_left
  · simp [hol, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_left hol] at h
  by_cases hsn : index.startingNumber % E2HS_BLOCKS = 0
  rotate_left
  · simp [hsn, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_left hsn] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hmis
  rcases hrb : readE2hsBlocks index.startingNumber 0 none triples with e | blocks
  · simp [hrb] at h
  simp only [hrb, pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnone := Option.eq_none_iff_forall_ne_some.mpr hmis
  rw [List.find?_eq_none] at hnone
  refine ⟨records, index, (E2store.decodeFile_eq_ok_iff.mp hf).1, ?_⟩
  rw [hT]
  refine ⟨hlen, hol, hsn, fun i hi' => ?_, hrb, rfl, rfl, fun r hr hty => ?_,
    (E2store.readIndex_eq_ok_iff.mp hi).1⟩
  rotate_left
  · have hfn := Option.eq_none_iff_forall_ne_some.mpr hfind
    rw [List.find?_eq_none] at hfn
    exact hfn r hr (by simpa using hty)
  have := hnone i (List.mem_range.mpr hi')
  simpa [List.getD_eq_getElem?_getD] using this

/-- An accepted file holds 8192 blocks from a multiple of 8192, with one offset per block. -/
theorem decodeE2hs_blocks_length {bytes : ByteArray} {e2hs : E2hs}
    (h : decodeE2hs bytes = .ok e2hs) :
    e2hs.blocks.length = E2HS_BLOCKS ∧ e2hs.startingNumber % E2HS_BLOCKS = 0 ∧
      e2hs.offsets.length = e2hs.blocks.length := by
  obtain ⟨_, _, -, hlen, hol, hsn, -, hrb, hoff, hstart, -⟩ := decodeE2hs_facts h
  have hbl := (readE2hsBlocks_spec hrb).1
  refine ⟨hbl.trans hlen, hstart ▸ hsn, ?_⟩
  rw [hoff, hol, hbl]

/-- In an accepted file, the offset of each block finds its header record, from the file start. -/
theorem decodeE2hs_offset {bytes : ByteArray} {e2hs : E2hs}
    -- The reader accepts the bytes as the file.
    (h : decodeE2hs bytes = .ok e2hs)
    -- The place `i` is that of a block.
    {i : Nat} (hi : i < e2hs.blocks.length) :
    -- The position `pos` counts from the start of the file.
    ∃ (pos length : Nat) (data : ByteArray) (withProof : HeaderWithProof),
      -- It is the offset of block `i`.
      (pos : Int) = e2hs.offsets.getD i 0 ∧
        -- A record of a compressed header with proof starts there, with `length` bytes of data.
        E2store.readHeader bytes pos = .ok ⟨COMPRESSED_HEADER_WITH_PROOF, length⟩ ∧
        -- The data after its 8-byte record header decompresses to the bytes `data`.
        Networking.Snappy.decodeFrames (bytes.extract (pos + 8) (pos + 8 + length)) = .ok data ∧
        -- Those bytes are the SSZ of a header with its proof.
        Ssz.SszType.decode data = .ok withProof ∧
        -- The header of block `i` is that header.
        withProof.header.data = e2hs.blocks[i].header.data ∧
        -- The proof of block `i` is that proof.
        withProof.proof.data = e2hs.blocks[i].proof.data := by
  obtain ⟨records, index, hd, -, -, -, hpos, hrb, hoff, -, -⟩ := decodeE2hs_facts h
  obtain ⟨hbl, hhd⟩ := readE2hsBlocks_spec hrb
  have hit : i < (takeTriples (records.drop 1)).1.length := hbl ▸ hi
  obtain ⟨hk, hrec, htype⟩ := takeTriples_spec (records.drop 1) i hit
  have hk' : 1 + 3 * i < records.length := by
    rw [List.length_drop] at hk
    omega
  have hrec' : records[1 + 3 * i] = ((takeTriples (records.drop 1)).1[i]).1 := by
    rw [← hrec, List.getElem_drop]
  obtain ⟨hh, hx⟩ := E2store.record_at hd hk'
  obtain ⟨data, withProof, hfr, hdec, hhdr, hprf⟩ := hhd i hi hit
  refine ⟨(E2store.recordStarts 0 records).getD (1 + 3 * i) 0,
    ((takeTriples (records.drop 1)).1[i]).1.data.size, data, withProof, ?_, ?_, ?_, hdec, hhdr,
    hprf⟩
  · rw [hoff, hpos i hit]
  · rw [hh, hrec', htype]
  · rw [hrec'] at hx
    rw [hx]
    exact hfr

/-- In an accepted file, the body and receipts records of each block follow its header record. -/
theorem decodeE2hs_parts {bytes : ByteArray} {e2hs : E2hs}
    -- The reader accepts the bytes as the file.
    (h : decodeE2hs bytes = .ok e2hs)
    -- The place `i` is that of a block.
    {i : Nat} (hi : i < e2hs.blocks.length) :
    -- The position `pos` counts from the start of the file.
    ∃ pos length bodyLength receiptsLength : Nat,
      -- It is the offset of block `i`.
      (pos : Int) = e2hs.offsets.getD i 0 ∧
        -- A record of a compressed header with proof starts there, with `length` bytes of data.
        E2store.readHeader bytes pos = .ok ⟨COMPRESSED_HEADER_WITH_PROOF, length⟩ ∧
        -- A body record follows it, with `bodyLength` bytes of data.
        E2store.readHeader bytes (pos + 8 + length) = .ok ⟨COMPRESSED_BODY, bodyLength⟩ ∧
        -- The data of the body record decompresses to the body of block `i`.
        Networking.Snappy.decodeFrames
            (bytes.extract (pos + 16 + length) (pos + 16 + length + bodyLength)) =
          .ok e2hs.blocks[i].body ∧
        -- A receipts record follows it, with `receiptsLength` bytes of data.
        E2store.readHeader bytes (pos + 16 + length + bodyLength) =
          .ok ⟨COMPRESSED_RECEIPTS, receiptsLength⟩ ∧
        -- The data of the receipts record decompresses to the receipts of block `i`.
        Networking.Snappy.decodeFrames
            (bytes.extract (pos + 24 + length + bodyLength)
              (pos + 24 + length + bodyLength + receiptsLength)) =
          .ok e2hs.blocks[i].receipts ∧
        -- The body is one RLP item.
        (∃ item, Rlp.decode e2hs.blocks[i].body = .ok item) ∧
        -- The receipts are one RLP item.
        (∃ item, Rlp.decode e2hs.blocks[i].receipts = .ok item) := by
  obtain ⟨records, index, hd, -, -, -, hpos, hrb, hoff, -, -⟩ := decodeE2hs_facts h
  obtain ⟨hbl, -⟩ := readE2hsBlocks_spec hrb
  have hit : i < (takeTriples (records.drop 1)).1.length := hbl ▸ hi
  obtain ⟨_, hrec, htype⟩ := takeTriples_spec (records.drop 1) i hit
  obtain ⟨hk, hrb1, htb, hrr, htr⟩ := takeTriples_parts (records.drop 1) i hit
  obtain ⟨hfb, hfr, hib, hir⟩ := readE2hsBlocks_parts hrb i hi hit
  have hk' : 3 + 3 * i < records.length := by
    rw [List.length_drop] at hk
    omega
  generalize hT : (takeTriples (records.drop 1)).1[i] = t at hrec htype hrb1 htb hrr htr hfb hfr
  have e0 : records[1 + 3 * i] = t.1 := by rw [← hrec, List.getElem_drop]
  have e1 : records[1 + 3 * i + 1] = t.2.1 := by
    rw [← hrb1, List.getElem_drop]
    simp only [Nat.add_assoc]
  have e2 : records[1 + 3 * i + 2] = t.2.2 := by
    rw [← hrr, List.getElem_drop]
    simp only [Nat.add_assoc]
  have s1 := recordStarts_succ 0 records (1 + 3 * i) (by omega)
  have s2 := recordStarts_succ 0 records (1 + 3 * i + 1) (by omega)
  rw [e0] at s1
  rw [e1] at s2
  obtain ⟨hh0, -⟩ := E2store.record_at hd (k := 1 + 3 * i) (by omega)
  obtain ⟨hh1, hx1⟩ := E2store.record_at hd (k := 1 + 3 * i + 1) (by omega)
  obtain ⟨hh2, hx2⟩ := E2store.record_at hd (k := 1 + 3 * i + 2) (by omega)
  rw [e0] at hh0
  rw [e1] at hh1 hx1
  rw [e2] at hh2 hx2
  rw [show 1 + 3 * i + 2 = 1 + 3 * i + 1 + 1 by omega, s2, s1] at hh2 hx2
  rw [s1] at hh1 hx1
  generalize hP : (E2store.recordStarts 0 records).getD (1 + 3 * i) 0 = pos at hh0 hh1 hx1 hh2 hx2
  rw [htype] at hh0
  rw [htb] at hh1
  rw [htr] at hh2
  have p1 : pos + 8 + t.1.data.size + 8 = pos + 16 + t.1.data.size := by omega
  have p2 : pos + 8 + t.1.data.size + 8 + t.2.1.data.size =
      pos + 16 + t.1.data.size + t.2.1.data.size := by omega
  have p3 : pos + 16 + t.1.data.size + t.2.1.data.size + 8 =
      pos + 24 + t.1.data.size + t.2.1.data.size := by omega
  rw [p1] at hx1
  rw [p2] at hh2 hx2
  rw [p3] at hx2
  refine ⟨pos, t.1.data.size, t.2.1.data.size, t.2.2.data.size, ?_, hh0, hh1, ?_, hh2, ?_,
    hib, hir⟩
  · rw [hoff, hpos i hit, hP]
  · rw [hx1, hfb]
  · rw [hx2, hfr]

/-- No other record of an accepted file has a type of the e2hs document. -/
theorem decodeE2hs_others {bytes : ByteArray} {e2hs : E2hs} (h : decodeE2hs bytes = .ok e2hs)
    {record : E2store.Record} (hr : record ∈ e2hs.others) : record.type ∉ E2HS_TYPES := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, hothers, -⟩ := decodeE2hs_facts h
  exact hothers record hr

/-- The header of each block of an accepted file decodes to one RLP item.

That item carries the number of its place, from the first number of the index. -/
theorem decodeE2hs_header {bytes : ByteArray} {e2hs : E2hs} (h : decodeE2hs bytes = .ok e2hs)
    {k : Nat} (hk : k < e2hs.blocks.length) :
    ∃ item, Rlp.decode e2hs.blocks[k].header = .ok item ∧
      Execution.Network.headerNumber item = .ok (e2hs.startingNumber + k) := by
  obtain ⟨_, _, -, -, -, -, -, hrb, -, hstart, -⟩ := decodeE2hs_facts h
  obtain ⟨item, hi, hnum, -⟩ := readE2hsBlocks_chain hrb hk
  refine ⟨item, hi, ?_⟩
  rw [hnum, hstart, Nat.zero_add]

/-- In an accepted file, each block after the first names the hash of the header before. -/
theorem decodeE2hs_parent {bytes : ByteArray} {e2hs : E2hs} (h : decodeE2hs bytes = .ok e2hs)
    {k : Nat} (hk : k + 1 < e2hs.blocks.length) {item : Rlp.Item}
    (hi : Rlp.decode e2hs.blocks[k + 1].header = .ok item) :
    Execution.Network.headerParent item =
      .ok (Cryptography.Hash.Keccak.keccak256 e2hs.blocks[k].header) := by
  obtain ⟨_, _, -, -, -, -, -, hrb, -, -, -⟩ := decodeE2hs_facts h
  obtain ⟨item', hi', -, -, hj⟩ := readE2hsBlocks_chain hrb hk
  cases hi.symm.trans hi'
  exact hj k rfl

/-- The blocks of an accepted file are read, as a chain, from some three records each. -/
theorem decodeE2hs_readBlocks {bytes : ByteArray} {e2hs : E2hs}
    (h : decodeE2hs bytes = .ok e2hs) :
    ∃ triples : List (E2store.Record × E2store.Record × E2store.Record),
      readE2hsBlocks e2hs.startingNumber 0 none triples = .ok e2hs.blocks := by
  obtain ⟨_, _, -, -, -, -, -, hrb, -, hstart, -⟩ := decodeE2hs_facts h
  exact ⟨_, hstart ▸ hrb⟩

/-- The first number of an accepted file is below `2^64`, as the index holds it in 8 bytes. -/
theorem decodeE2hs_startingNumber_lt {bytes : ByteArray} {e2hs : E2hs}
    (h : decodeE2hs bytes = .ok e2hs) : e2hs.startingNumber < 2 ^ 64 := by
  obtain ⟨_, _, -, -, -, -, -, -, -, hstart, -, hlt⟩ := decodeE2hs_facts h
  exact hstart ▸ hlt

end EthLib.Execution.History
