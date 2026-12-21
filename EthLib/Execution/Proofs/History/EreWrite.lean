module

public import EthLib.Execution.Proofs.History.Ere
public import EthLib.Serialization.Proofs.E2store
public import EthLib.Networking.Proofs.Snappy.FrameEncode
import EthLib.Serialization.Proofs.Rlp.Codec
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.U256

/-!
# Proofs: the writer of an ere file

The conditions for writing an ere file and a round trip for files the reader accepts.

In the round trip, only the offsets of the index change, since the writer compresses each part anew.

The writer reads neither the list of the parts nor the difficulty of each block.
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Serialization

/-- RLP encodes a typed proof exactly when its object is below `2^64 - 10` bytes. -/
private theorem encode_typedProof_ok_iff (proofType : ProofType) (object : ByteArray) :
    (∃ bytes, Rlp.encode (.list [.scalar proofType.toNat, .bytes object]) = .ok bytes) ↔
      object.size + 10 < 2 ^ 64 := by
  -- The type is below 128, so it encodes to one byte.
  have small : proofType.toNat < 128 := by cases proofType <;> decide
  obtain ⟨t, ht, -⟩ := Rlp.encode_scalar_exists_ok proofType.toNat (by omega)
  have tSize : t.size = 1 := by
    rw [Rlp.encode_scalar_size _ (by
      have := Base.ByteOrder.byteLength_le_of_lt (x := proofType.toNat) (k := 1) (by omega)
      omega) _ ht, ite_eq_left small]
  by_cases fits : object.size < 2 ^ 64
  -- Then the object encodes, and the list encodes when its payload is below `2^64` bytes.
  · obtain ⟨o, ho, -⟩ := Rlp.encode_bytes_exists_ok object fits
    have join : Rlp.joinEncodings [.scalar proofType.toNat, .bytes object] = .ok (t ++ o) := by
      simp [Rlp.joinEncodings, Rlp.joinEncodingsFrom, ht, ho, bind, Except.bind]
    rw [Rlp.encode_list_succeeds_iff _ _ join, ByteArray.size_append, tSize,
      Rlp.encode_bytes_size _ _ ho]
    by_cases long : 2 ^ 56 ≤ object.size
    -- From `2^56` bytes, the prefix of the object has 9 bytes, so the payload has 10 more.
    · have eight : Base.ByteOrder.byteLength object.size = 8 :=
        Base.ByteOrder.byteLength_eq_of_bounds (k := 7) (by omega) (by omega)
      have notSingle : Rlp.isSingleLowByte object = false := by
        unfold Rlp.isSingleLowByte
        split <;> simp_all
      rw [notSingle, eight, ite_eq_right (by simp), ite_eq_right (by omega)]
      omega
    -- Below `2^56` bytes, the prefix has at most 8 bytes, and both sides hold.
    · have seven := Base.ByteOrder.byteLength_le_of_lt (x := object.size) (k := 7) (by omega)
      by_cases single : Rlp.isSingleLowByte object = true
      · rw [ite_eq_left single]
        omega
      · rw [ite_eq_right single]
        by_cases short : object.size < 56
        · rw [ite_eq_left short]
          omega
        · rw [ite_eq_right short]
          omega
  -- Otherwise the object, and so the list, has no encoding.
  · have fails : ∀ bytes, Rlp.encode (.bytes object) ≠ .ok bytes := fun bytes h =>
      fits ((Rlp.encode_bytes_succeeds_iff object).mp ⟨bytes, h⟩)
    cases ho : Rlp.encode (.bytes object) with
    | ok o => exact absurd ho (fails o)
    | error err =>
      rw [Rlp.encode_list_of_joinEncodings_error _ err (by
        simp [Rlp.joinEncodings, Rlp.joinEncodingsFrom, ht, ho, bind, Except.bind])]
      exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by omega)⟩

/-- The writer can make the proof records exactly when RLP can encode every typed proof. -/
private theorem ereProofRecords_ok_iff (i : Nat) (blocks : List EreBlock) :
    (∃ records, ereProofRecords i blocks = .ok records) ↔
      ∀ block ∈ blocks, ∀ proofType object, block.proof = some (.typed proofType object) →
        ∃ bytes, Rlp.encode (.list [.scalar proofType.toNat, .bytes object]) = .ok bytes := by
  induction blocks generalizing i with
  | nil => simp [ereProofRecords]
  | cons block rest ih =>
    have head : (∃ record, block.proof.mapM (ereProofRecord i) = .ok record) ↔
        ∀ proofType object, block.proof = some (.typed proofType object) →
          ∃ bytes, Rlp.encode (.list [.scalar proofType.toNat, .bytes object]) = .ok bytes := by
      cases h : block.proof with
      | none => simp [pure, Except.pure]
      | some proof =>
        cases proof with
        | genesis data => simp [ereProofRecord, Base.map_ok_iff]
        | typed proofType object =>
          simp only [Option.mapM_some, ereProofRecord, pure, Except.pure, map_bind,
            Base.bind_ok_iff, Base.mapError_ok_iff, Base.map_ok_iff, Except.ok.injEq,
            exists_eq_left', Option.some.injEq, EreProof.typed.injEq, and_imp,
            forall_apply_eq_imp_iff, forall_eq']
          exact ⟨fun ⟨_, bytes, encoded, _⟩ => ⟨bytes, encoded⟩,
            fun ⟨bytes, encoded⟩ => ⟨_, bytes, encoded, rfl⟩⟩
    simp only [ereProofRecords, Base.bind_ok_iff, List.forall_mem_cons, ← head, ← ih (i + 1)]
    constructor
    · rintro ⟨_, record, hrecord, records, hrecords, _⟩
      exact ⟨⟨record, hrecord⟩, ⟨records, hrecords⟩⟩
    · rintro ⟨⟨record, hrecord⟩, ⟨records, hrecords⟩⟩
      exact ⟨record.toList ++ records, record, hrecord, records, hrecords, rfl⟩

/-- The writer makes its runs exactly when each typed proof object is below `2^64 - 10` bytes. -/
theorem ereRuns_ok_iff {blocks : List EreBlock} :
    (∃ runs, ereRuns blocks = .ok runs) ↔
      ∀ block ∈ blocks, ∀ proofType object, block.proof = some (.typed proofType object) →
        object.size + 10 < 2 ^ 64 := by
  have records := ereProofRecords_ok_iff 0 blocks
  simp only [encode_typedProof_ok_iff] at records
  rw [← records]
  cases h : ereProofRecords 0 blocks <;> simp [ereRuns, h, bind, Except.bind, pure, Except.pure]

/-- The dynamic index has three fixed words and one word per offset, at 8 bytes per word. -/
theorem size_encodeDynamicIndex (index : DynamicIndex) :
    (encodeDynamicIndex index).size = 24 + 8 * index.offsets.flatten.length := by
  have offsetsSize : (index.offsets.flatten.flatMap E2store.int64Bytes).length =
      8 * index.offsets.flatten.length :=
    Base.length_flatMap_eq_mul fun _ _ => by simp [E2store.int64Bytes, E2store.uint64Bytes]
  simp only [encodeDynamicIndex, ByteArray.size, List.size_toArray, List.length_append,
    offsetsSize, E2store.uint64Bytes, Vector.length_toList]
  omega

/-- The ere writer succeeds exactly when the first number, the proof objects and the records fit. -/
theorem encodeEre_ok_iff {ere : Ere} :
    -- The writer gives bytes exactly when the facts below hold.
    (∃ out, encodeEre ere = .ok out) ↔
      -- The first number fits the 8 bytes of the index.
      ere.startingNumber < 2 ^ 64 ∧
      -- Each typed proof object is small enough for RLP, so the writer makes its runs.
      (∀ block ∈ ere.blocks, ∀ proofType object, block.proof = some (.typed proofType object) →
        object.size + 10 < 2 ^ 64) ∧
      -- For the runs that the writer makes:
      ∀ runs, ereRuns ere.blocks = .ok runs →
        -- each record before the index has fewer than `2^32` data bytes,
        (∀ record ∈ ereFrontRecords ere runs, record.data.size < 2 ^ 32) ∧
        -- and the index, of 24 bytes plus 8 per offset, has fewer too.
        24 + 8 * (ereOffsets ere runs).flatten.length < 2 ^ 32 := by
  by_cases start : ere.startingNumber < 2 ^ 64
  · simp only [encodeEre, start, ↓reduceIte, true_and, Base.bind_ok_iff, Base.mapError_ok_iff]
    constructor
    · rintro ⟨out, runs, hruns, written⟩
      obtain ⟨fits, -⟩ := E2store.encode_eq_ok_iff.mp written
      refine ⟨ereRuns_ok_iff.mp ⟨runs, hruns⟩, fun runs' hruns' => ?_⟩
      rw [hruns] at hruns'
      cases hruns'
      refine ⟨fun record hr => fits record (List.mem_append_left _ hr), ?_⟩
      have hindex : (encodeDynamicIndex
          ⟨ere.startingNumber, runs.components.length, ereOffsets ere runs⟩).size < 2 ^ 32 :=
        fits _ (List.mem_append_right _ (List.mem_singleton_self _))
      simpa only [size_encodeDynamicIndex] using hindex
    · rintro ⟨proofs, sizes⟩
      obtain ⟨runs, hruns⟩ := ereRuns_ok_iff.mpr proofs
      obtain ⟨hfront, hindex⟩ := sizes runs hruns
      refine ⟨_, runs, hruns, E2store.encode_eq_ok_iff.mpr ⟨fun record hr => ?_, rfl⟩⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hfront record hr
      · rw [List.mem_singleton.mp hr]
        simpa only [size_encodeDynamicIndex] using hindex
  · simp [encodeEre, start, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A Proof record that the reader accepts holds a typed proof. -/
theorem readProof_typed {i : Nat} {record : E2store.Record} {proof : EreProof}
    (h : readProof i record = .ok proof) :
    ∃ proofType object, proof = .typed proofType object := by
  unfold readProof at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | exact ⟨_, _, (Except.ok.inj h).symm⟩ | cases h

/-- The Proof record that the writer makes of a typed proof reads back as that proof. -/
private theorem readProof_ereProofRecord {i : Nat} {proofType : ProofType} {object : ByteArray}
    {record : E2store.Record} (h : ereProofRecord i (.typed proofType object) = .ok record) :
    readProof i record = .ok (.typed proofType object) := by
  unfold ereProofRecord at h
  simp only [bind, Except.bind] at h
  rcases hb : Rlp.encode (.list [.scalar proofType.toNat, .bytes object]) with e | bytes
  · simp [hb, Except.mapError] at h
  simp only [hb, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hdec := Rlp.decode_encode _ _ hb
  have hty : ProofType.ofNat? proofType.toNat = some proofType := by cases proofType <;> rfl
  unfold readProof
  simp only [decompressPart, Networking.Proofs.Snappy.FrameEncode.decodeFrames_encodeFrames,
    ereRlpItem, hdec, Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [Rlp.Item.fields_list (by rfl)]
  have h0 : Rlp.Item.field 0 (Rlp.Item.scalar proofType.toNat) = .ok proofType.toNat :=
    Rlp.Item.field_toItem 0 proofType.toNat
  have h1 : Rlp.Item.field 1 (Rlp.Item.bytes object) = .ok object :=
    Rlp.Item.field_toItem 1 object
  simp only [h0, h1, hty]

/-- The record of a compressed part, as the writer makes it. -/
private def partRecord (type : UInt16) (bytes : ByteArray) : E2store.Record :=
  ⟨type, Networking.Snappy.encodeFrames bytes⟩

/-- The record of a total difficulty, as the writer makes it. -/
private def tdRecord (td : Base.U256) : E2store.Record :=
  ⟨TOTAL_DIFFICULTY, ⟨(Base.ByteOrder.toLE 32 td.toNat).toArray⟩⟩

/-- Two optional records, both there or both missing, that read alike, map alike. -/
private theorem option_mapM_congr {α β : Type} {f : α → Except EreError β} {o o' : Option α}
    (h : ∀ a b, o = some a → o' = some b → f b = f a) (hn : o = none ↔ o' = none) :
    o'.mapM f = o.mapM f := by
  cases o with
  | none => rw [hn.mp rfl]
  | some a =>
    cases o' with
    | none => exact absurd (hn.mpr rfl) (by simp)
    | some b => simp [Option.mapM, h a b rfl rfl]

/-- A block that reads from some records reads from the records that the writer makes of it. -/
private theorem readEreBlock_write {start i : Nat} {orig w : BlockRecords} {block : EreBlock}
    {parent : Base.Hash32}
    -- Some records read as the block, with the parent hash in its header.
    (hread : readEreBlock start i orig = .ok (block, parent))
    -- The new header record holds the header, compressed.
    (hh : w.1.data = Networking.Snappy.encodeFrames block.header)
    -- The new body record holds the body, compressed.
    (hb : w.2.1.data = Networking.Snappy.encodeFrames block.body)
    -- The new receipts record, if any, is the one the writer makes of the receipts.
    (hr : w.2.2.1 = block.receipts.map (partRecord COMPRESSED_SLIM_RECEIPTS))
    -- The new record of the total difficulty, if any, is the one the writer makes of it.
    (ht : w.2.2.2.1 = block.totalDifficulty.map tdRecord)
    -- A proof of the block gives the new proof record that the writer makes of it.
    (hp : ∀ p, block.proof = some p → ∃ record, ereProofRecord i p = .ok record ∧
      w.2.2.2.2 = some record)
    -- A block with no proof has no new proof record.
    (hp' : block.proof = none → w.2.2.2.2 = none) :
    -- The new records read as the same block, with the same parent hash.
    readEreBlock start i w = .ok (block, parent) := by
  obtain ⟨hdec, hrecs, htds, hprfs⟩ := readEreBlock_parts hread
  obtain ⟨hdec1, hsr, hst, hsp, -⟩ := readEreBlock_spec hread
  obtain ⟨h0, b0, r0, t0, p0⟩ := orig
  obtain ⟨h1, b1, r1, t1, p1⟩ := w
  simp only at hh hb hr ht hp hp' hdec hrecs htds hprfs hdec1 hsr hst hsp
  have E1 : decompressPart i h1 = decompressPart i h0 := by
    simp [decompressPart, hh, hdec1, Networking.Proofs.Snappy.FrameEncode.decodeFrames_encodeFrames]
  have E2 : decompressPart i b1 = decompressPart i b0 := by
    simp [decompressPart, hb, hdec, Networking.Proofs.Snappy.FrameEncode.decodeFrames_encodeFrames]
  have H3b : r0 = none ↔ r1 = none := by
    rw [hr]
    cases r0 <;> cases hrc : block.receipts <;> simp_all
  have H3a : ∀ a b, r0 = some a → r1 = some b → decompressPart i b = decompressPart i a := by
    intro a b ha hb
    obtain ⟨rc, he, hd⟩ := hrecs a ha
    rw [hr, he] at hb
    obtain rfl := Option.some.inj hb.symm
    simp [decompressPart, partRecord, hd,
      Networking.Proofs.Snappy.FrameEncode.decodeFrames_encodeFrames]
  have H4b : t0 = none ↔ t1 = none := by
    rw [ht]
    cases t0 <;> cases hrc : block.totalDifficulty <;> simp_all
  have H5b : p0 = none ↔ p1 = none := by
    cases hbp : block.proof with
    | none =>
      rw [hp' hbp]
      rw [hbp] at hsp
      cases p0 <;> simp_all
    | some q =>
      obtain ⟨record, -, hw⟩ := hp q hbp
      rw [hw]
      rw [hbp] at hsp
      cases p0 <;> simp_all
  have key : readEreBlock start i (h1, b1, r1, t1, p1) =
      readEreBlock start i (h0, b0, r0, t0, p0) := by
    unfold readEreBlock
    simp only [E1, E2]
    rw [option_mapM_congr (o := r0) (o' := r1) (f := _) H3a H3b,
      option_mapM_congr (o := t0) (o' := t1) (f := _) ?h4a H4b,
      option_mapM_congr (o := p0) (o' := p1) (f := _) ?h5a H5b]
    case h4a =>
      intro a b ha hb
      obtain ⟨x, hx, hv⟩ := htds a ha
      rw [ht, hv] at hb
      obtain rfl := Option.some.inj hb.symm
      have hb2 : ∀ v : Base.U256, ereBytes32Of (tdRecord v) =
          .ok (Base.ByteOrder.toLE 32 v.toNat) := fun v => by simp [ereBytes32Of, tdRecord]
      simp only [hb2, hx, bind, Except.bind, pure, Except.pure, Base.U256.ofNat_ofLE_toLE]
    case h5a =>
      intro a b ha hb
      obtain ⟨proof, hpf, hz, hnz⟩ := hprfs a ha
      obtain ⟨record, hrec, hw⟩ := hp proof hpf
      obtain rfl := Option.some.inj (hb.symm.trans hw)
      by_cases z : start + i = 0
      · have hg := hz z
        subst hg
        unfold ereProofRecord at hrec
        obtain rfl := Except.ok.inj hrec
        simp [z]
      · obtain ⟨t, o, rfl⟩ := readProof_typed (hnz z)
        rw [ite_eq_right z, ite_eq_right z, hnz z, readProof_ereProofRecord hrec]
  rw [key]
  exact hread

/-- Reading blocks reads on from the first block if it passes its checks. -/
private theorem readEreBlocks_cons_of {start i : Nat} {before : Option (Base.Hash32 × Option Nat)}
    {r : BlockRecords} {rest : List BlockRecords} {block : EreBlock} {parent : Base.Hash32}
    {bs : List EreBlock}
    -- The first records read as block `i`, with the parent hash in its header.
    (hr : readEreBlock start i r = .ok (block, parent))
    -- The parent hash is the hash of the block before, and a total difficulty adds this one.
    (hlink : ∀ hash tdBefore, before = some (hash, tdBefore) → parent = hash ∧
      ∀ tb v, tdBefore = some tb → block.totalDifficulty = some v →
        v.toNat = tb + block.difficulty)
    -- A first block numbered 0 with no block before has its difficulty as total difficulty.
    (hfirst : before = none → start = 0 →
      ∀ v, block.totalDifficulty = some v → v.toNat = block.difficulty)
    -- The rest read as the blocks after it, with its hash and total difficulty before them.
    (hbs : readEreBlocks start (i + 1) (some (Cryptography.Hash.Keccak.keccak256 block.header,
      block.totalDifficulty.map (·.toNat))) rest = .ok bs) :
    -- All the records read as that block, then those.
    readEreBlocks start i before (r :: rest) = .ok (block :: bs) := by
  rw [readEreBlocks]
  simp only [hr, bind, Except.bind, hbs]
  rcases before with _ | ⟨hash, tdBefore⟩
  · cases htd : block.totalDifficulty with
    | none => simp [pure, Except.pure]
    | some v =>
      have hv := hfirst rfl
      by_cases hs : start = 0
      · simp [hs, hv hs v htd, pure, Except.pure]
      · simp [hs, pure, Except.pure]
  · obtain ⟨h1, h2⟩ := hlink hash tdBefore rfl
    subst h1
    cases htd : block.totalDifficulty with
    | none => simp [pure, Except.pure]
    | some v =>
      cases tdBefore with
      | none => simp [pure, Except.pure]
      | some tb => simp [h2 tb v rfl htd, pure, Except.pure]

/-- Records that read to the same blocks, at their places, give the same blocks in a chain. -/
private theorem readEreBlocks_congr {start : Nat} {ts : List BlockRecords}
    {blocks : List EreBlock} :
    -- The statement holds for every first place `i`, link `before` and records `ts'`.
    ∀ {i : Nat} {before : Option (Base.Hash32 × Option Nat)} {ts' : List BlockRecords},
      -- The first records read as the blocks.
      readEreBlocks start i before ts = .ok blocks →
      -- The other records have as many entries.
      ts'.length = ts.length →
      -- Each entry of the others reads alone as the block that the first entry reads as.
      (∀ k (hk : k < ts.length) (hk' : k < ts'.length) block parent,
        readEreBlock start (i + k) ts[k] = .ok (block, parent) →
          readEreBlock start (i + k) ts'[k] = .ok (block, parent)) →
      -- The other records read as the same blocks.
      readEreBlocks start i before ts' = .ok blocks := by
  induction ts generalizing blocks with
  | nil =>
    intro i before ts' h hl _
    rw [readEreBlocks] at h
    cases h
    obtain rfl := List.length_eq_zero_iff.mp hl
    rfl
  | cons r rest ih =>
    intro i before ts' h hl hk
    obtain ⟨block, parent, bs, hr, hlink, hfirst, hbs, rfl⟩ := readEreBlocks_link h
    cases ts' with
    | nil => simp at hl
    | cons r' rest' =>
      have h0 := hk 0 (by simp) (by simp) block parent (by simpa using hr)
      refine readEreBlocks_cons_of (by simpa using h0) hlink hfirst
        (ih hbs (by simpa using hl) fun k hk1 hk2 b p hb => ?_)
      have := hk (k + 1) (by simpa using hk1) (by simpa using hk2) b p
        (by rw [show i + (k + 1) = i + 1 + k by omega]; simpa using hb)
      rw [show i + (k + 1) = i + 1 + k by omega] at this
      simpa using this

/-- The records of a part that the blocks all hold, or none hold, are one per block, or none. -/
private theorem partOf_filterMap {α : Type} (f : α → Option E2store.Record) (L : List α)
    (hu : (∀ a ∈ L, (f a).isSome) ∨ (∀ a ∈ L, f a = none)) (k : Nat) :
    (partOf (L.filterMap f) L.length)[k]? = (L[k]?).map f := by
  rcases hu with hu | hu
  · -- Every block has the record: the part is one record per block, in order.
    obtain ⟨g, hg⟩ : ∃ g : α → E2store.Record, ∀ a ∈ L, f a = some (g a) :=
      ⟨fun a => (f a).getD ⟨0, .empty⟩, fun a ha => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hu a ha)
        simp [hv]⟩
    have hfm : L.filterMap f = L.map g := by
      induction L with
      | nil => rfl
      | cons a l ih =>
        rw [List.filterMap_cons_some (hg a (by simp)), List.map_cons,
          ih (fun x hx => hu x (by simp [hx])) (fun x hx => hg x (by simp [hx]))]
    rw [hfm]
    cases L with
    | nil => simp [partOf]
    | cons a l =>
      unfold partOf
      rw [ite_eq_right (by simp), List.getElem?_map, List.getElem?_map]
      cases hk : (a :: l)[k]? with
      | none => rfl
      | some x =>
        have := hg x (List.mem_of_getElem? hk)
        simp [this]
  · have hnil : L.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun a ha => hu a ha
    rw [hnil]
    simp only [partOf, List.isEmpty_nil, ↓reduceIte, List.getElem?_replicate]
    cases hk : L[k]? with
    | none => simp [List.getElem?_eq_none_iff.mp hk]
    | some x =>
      have := hu x (List.mem_of_getElem? hk)
      simp [this, (List.getElem?_eq_some_iff.mp hk).1]

/-- Blocks that hold no proof write no Proof record. -/
private theorem ereProofRecords_none : ∀ (blocks : List EreBlock) (i : Nat),
    -- No block holds a proof.
    (∀ b ∈ blocks, b.proof = none) →
    -- The writer makes no Proof record.
    ereProofRecords i blocks = .ok []
  | [], _, _ => rfl
  | b :: bs, i, h => by
    rw [ereProofRecords, h b (by simp)]
    simp only [Option.mapM, pure, Except.pure, bind, Except.bind, Option.toList,
      ereProofRecords_none bs (i + 1) (fun x hx => h x (by simp [hx]))]
    rfl

/-- Blocks that all hold a proof write one Proof record each, as the writer makes it of a block. -/
private theorem ereProofRecords_some :
    -- The statement holds for every list of blocks, first place `i` and records `recs`.
    ∀ (blocks : List EreBlock) (i : Nat) (recs : List E2store.Record),
    -- Each block holds a proof.
    (∀ b ∈ blocks, b.proof.isSome) →
    -- The writer makes Proof records of the blocks.
    ereProofRecords i blocks = .ok recs →
      -- There is one record per block.
      recs.length = blocks.length ∧ ∀ k (hk : k < blocks.length) (hk2 : k < recs.length),
        -- Each record is the one that the writer makes of the proof of its block.
        ∃ p, blocks[k].proof = some p ∧ ereProofRecord (i + k) p = .ok recs[k]
  | [], _, recs, _, h => by
    rw [ereProofRecords] at h
    cases h
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | b :: bs, i, recs, hs, h => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hs b (by simp))
    rw [ereProofRecords, hp] at h
    simp only [Option.mapM, bind, Except.bind, Functor.map, Except.map] at h
    rcases hr : ereProofRecord i p with e | record
    · simp [hr] at h
    rw [hr] at h
    simp only at h
    rcases hrest : ereProofRecords (i + 1) bs with e | rest
    · simp [hrest] at h
    rw [hrest] at h
    simp only [pure, Except.pure, Option.toList, Except.ok.injEq] at h
    subst h
    obtain ⟨hl, hk⟩ := ereProofRecords_some bs (i + 1) rest
      (fun x hx => hs x (by simp [hx])) hrest
    refine ⟨by simp [hl], fun k hk1 hk2 => ?_⟩
    cases k with
    | zero => exact ⟨p, hp, by simpa using hr⟩
    | succ k =>
      obtain ⟨q, hq, hrq⟩ := hk k (by simpa using hk1) (by simpa using hk2)
      exact ⟨q, by simpa using hq, by
        rw [show i + (k + 1) = i + 1 + k by omega]; simpa using hrq⟩

/-- Picking from a list where all or no elements give a value keeps all of them or none. -/
private theorem filterMap_length_or {α β : Type} (f : α → Option β) (L : List α)
    (hu : (∀ a ∈ L, (f a).isSome) ∨ (∀ a ∈ L, f a = none)) :
    L.filterMap f = [] ∨ (L.filterMap f).length = L.length := by
  rcases hu with hu | hu
  · right
    induction L with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hu a (by simp))
      rw [List.filterMap_cons_some hv, List.length_cons, List.length_cons,
        ih fun x hx => hu x (by simp [hx])]
  · exact Or.inl (List.filterMap_eq_nil_iff.mpr hu)

/-- The blocks of an accepted file read from the records that the writer makes of them. -/
private theorem readEreBlocks_write {start : Nat} {parts : List BlockRecords}
    {blocks : List EreBlock}
    -- Some records read as the blocks, from the first block on.
    (hrb : readEreBlocks start 0 none parts = .ok blocks)
    -- Either every block has receipts or none has.
    (hr : (∀ b ∈ blocks, b.receipts.isSome) ∨ ∀ b ∈ blocks, b.receipts = none)
    -- Either every block has a total difficulty or none has.
    (ht : (∀ b ∈ blocks, b.totalDifficulty.isSome) ∨
      ∀ b ∈ blocks, b.totalDifficulty = none)
    -- Either every block has a proof or none has.
    (hp : (∀ b ∈ blocks, b.proof.isSome) ∨ ∀ b ∈ blocks, b.proof = none)
    {H B R T P : List E2store.Record}
    -- The header records hold the headers, compressed.
    (hH : H = blocks.map fun block =>
      (⟨COMPRESSED_HEADER, Networking.Snappy.encodeFrames block.header⟩ : E2store.Record))
    -- The body records hold the bodies, compressed.
    (hB : B = blocks.map fun block =>
      (⟨COMPRESSED_BODY, Networking.Snappy.encodeFrames block.body⟩ : E2store.Record))
    -- The receipts records hold the receipts that there are, compressed.
    (hR : R = blocks.filterMap fun block =>
      block.receipts.map fun receipts =>
        (⟨COMPRESSED_SLIM_RECEIPTS, Networking.Snappy.encodeFrames receipts⟩ : E2store.Record))
    -- The records of the total difficulty hold those that there are, on 32 bytes, little-endian.
    (hT : T = blocks.filterMap fun block => block.totalDifficulty.map fun td =>
      (⟨TOTAL_DIFFICULTY, ⟨(Base.ByteOrder.toLE 32 td.toNat).toArray⟩⟩ : E2store.Record))
    -- The proof records are the ones that the writer makes.
    (hP : ereProofRecords 0 blocks = .ok P) :
    -- Those parts, joined block by block, read as the same blocks.
    readEreBlocks start 0 none (H.zip (B.zip ((partOf R blocks.length).zip
      ((partOf T blocks.length).zip (partOf P blocks.length))))) = .ok blocks := by
  have hlen := (readEreBlocks_spec hrb).1
  have hPk : ∀ k (hk : k < blocks.length),
      (∀ p, blocks[k].proof = some p → ∃ record, ereProofRecord k p = .ok record ∧
        (partOf P blocks.length)[k]? = some (some record)) ∧
      (blocks[k].proof = none → (partOf P blocks.length)[k]? = some none) := by
    intro k hk
    rcases hp with hs | hn
    · obtain ⟨hl, hrec⟩ := ereProofRecords_some blocks 0 P hs hP
      have hne : ¬P.isEmpty := by
        simp only [List.isEmpty_iff]
        intro h
        simp [h] at hl
        omega
      have hkP : k < P.length := by omega
      have hpo : partOf P blocks.length = P.map some := by
        unfold partOf
        rw [ite_eq_right hne]
      refine ⟨fun p hpk => ?_, fun hpk => ?_⟩
      · obtain ⟨q, hq, hrq⟩ := hrec k hk hkP
        rw [hpk] at hq
        obtain rfl := Option.some.inj hq
        exact ⟨P[k], by simpa using hrq, by rw [hpo]; simp [hkP]⟩
      · obtain ⟨q, hq, -⟩ := hrec k hk hkP
        rw [hpk] at hq
        cases hq
    · have hP0 := ereProofRecords_none blocks 0 hn
      rw [hP0] at hP
      obtain rfl := Except.ok.inj hP
      refine ⟨fun p hpk => ?_, fun _ => ?_⟩
      · rw [hn _ (List.getElem_mem hk)] at hpk
        cases hpk
      · simp [partOf, hk]
  have hRl := filterMap_length_or (fun block : EreBlock => block.receipts.map fun receipts =>
    (⟨COMPRESSED_SLIM_RECEIPTS, Networking.Snappy.encodeFrames receipts⟩ : E2store.Record))
    blocks (by simpa using hr)
  have hTl := filterMap_length_or (fun block : EreBlock => block.totalDifficulty.map fun td =>
    (⟨TOTAL_DIFFICULTY, ⟨(Base.ByteOrder.toLE 32 td.toNat).toArray⟩⟩ : E2store.Record))
    blocks (by simpa using ht)
  rw [← hR] at hRl
  rw [← hT] at hTl
  have hPl : P = [] ∨ P.length = blocks.length := by
    rcases hp with hs | hn
    · exact Or.inr (ereProofRecords_some blocks 0 P hs hP).1
    · have := ereProofRecords_none blocks 0 hn
      rw [this] at hP
      exact Or.inl (Except.ok.inj hP).symm
  have hlR := partOf_length hRl
  have hlT := partOf_length hTl
  have hlP := partOf_length hPl
  refine readEreBlocks_congr hrb (by
    simp only [List.length_zip, hH, hB, List.length_map, hlR, hlT, hlP]
    omega) fun k hk hk' block parent hread => ?_
  have hkb : k < blocks.length := by omega
  obtain ⟨parent', hread'⟩ := readEreBlocks_each hrb k hkb hk
  rw [hread] at hread'
  obtain ⟨hbk, -⟩ := Prod.mk.inj (Except.ok.inj hread')
  subst hbk
  refine readEreBlock_write hread ?_ ?_ ?_ ?_ ?_ ?_
  · simp [hH]
  · simp [hB]
  · simp only [List.getElem_zip]
    have h2 := partOf_filterMap (fun block : EreBlock => block.receipts.map fun r =>
      (⟨COMPRESSED_SLIM_RECEIPTS, Networking.Snappy.encodeFrames r⟩ : E2store.Record)) blocks
      (by simpa using hr) k
    rw [← hR, List.getElem?_eq_getElem (by rw [hlR]; exact hkb), List.getElem?_eq_getElem hkb]
      at h2
    exact Option.some.inj h2
  · simp only [List.getElem_zip]
    have h2 := partOf_filterMap (fun block : EreBlock => block.totalDifficulty.map fun td =>
      (⟨TOTAL_DIFFICULTY, ⟨(Base.ByteOrder.toLE 32 td.toNat).toArray⟩⟩ : E2store.Record))
      blocks (by simpa using ht) k
    rw [← hT, List.getElem?_eq_getElem (by rw [hlT]; exact hkb), List.getElem?_eq_getElem hkb]
      at h2
    exact Option.some.inj h2
  · intro p hpk
    obtain ⟨record, hrec, hw⟩ := (hPk k hkb).1 p hpk
    refine ⟨record, by simpa using hrec, ?_⟩
    simp only [List.getElem_zip]
    rw [List.getElem?_eq_getElem (by rw [hlP]; exact hkb)] at hw
    exact Option.some.inj hw
  · intro hpk
    have hw := (hPk k hkb).2 hpk
    simp only [List.getElem_zip]
    rw [List.getElem?_eq_getElem (by rw [hlP]; exact hkb)] at hw
    exact Option.some.inj hw

/-- A part of the blocks is empty exactly when no block holds it, given at least one block. -/
private theorem filterMap_isEmpty {α β : Type} (f : α → Option β) (L : List α) (flag : Bool)
    (hf : ∀ a ∈ L, (f a).isSome = flag) (hL : L ≠ []) : (L.filterMap f).isEmpty = !flag := by
  cases flag
  · have : L.filterMap f = [] :=
      List.filterMap_eq_nil_iff.mpr fun a ha => by simpa using hf a ha
    simp [this]
  · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hL
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf a (by simp))
    simp [List.filterMap_cons_some hv]

/-- A Proof record that the writer makes has the type of a Proof record. -/
private theorem ereProofRecord_type {i : Nat} {p : EreProof} {q : E2store.Record}
    (h : ereProofRecord i p = .ok q) : q.type = PROOF := by
  cases p with
  | genesis data =>
    unfold ereProofRecord at h
    obtain rfl := Except.ok.inj h
    rfl
  | typed proofType object =>
    unfold ereProofRecord at h
    simp only [bind, Except.bind] at h
    rcases hb : Rlp.encode (.list [.scalar proofType.toNat, .bytes object]) with e | bytes
    · simp [hb, Except.mapError] at h
    · simp only [hb, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rfl

/-- The Proof records that the writer makes have the type of a Proof record. -/
private theorem ereProofRecords_type : ∀ (blocks : List EreBlock) (i : Nat)
    (recs : List E2store.Record),
    -- The writer makes Proof records of the blocks.
    ereProofRecords i blocks = .ok recs →
      -- Each of them has the type of a Proof record.
      ∀ r ∈ recs, r.type = PROOF
  | [], _, recs, h => by
    rw [ereProofRecords] at h
    cases h
    simp
  | b :: bs, i, recs, h => by
    rw [ereProofRecords] at h
    simp only [bind, Except.bind] at h
    rcases hr : b.proof.mapM (ereProofRecord i) with e | record
    · simp [hr] at h
    rw [hr] at h
    simp only at h
    rcases hrest : ereProofRecords (i + 1) bs with e | rest
    · simp [hrest] at h
    rw [hrest] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro r hmem
    rcases List.mem_append.mp hmem with hm | hm
    · cases hp : b.proof with
      | none => simp [hp, Option.mapM, pure, Except.pure] at hr; subst hr; simp at hm
      | some p =>
        rw [hp] at hr
        cases hq : ereProofRecord i p with
        | error e => simp [Option.mapM, hq, Functor.map, Except.map] at hr
        | ok q =>
          simp only [Option.mapM, hq, Functor.map, Except.map, Except.ok.injEq] at hr
          subst hr
          simp only [Option.toList, List.mem_singleton] at hm
          subst hm
          exact ereProofRecord_type hq
    · exact ereProofRecords_type bs (i + 1) rest hrest r hm

/-- A part with a record per block, or none, passes its check. -/
private theorem checkPart_of {type : UInt16} {run : List E2store.Record} {count : Nat}
    (h : run = [] ∨ run.length = count) : checkPart type run count = .ok () := by
  unfold checkPart
  rw [ite_eq_left (by rcases h with h | h <;> simp [h])]
  rfl

/-- Rows built part by part have one entry per part, each from the run of its part. -/
private theorem foldr_rows (run : UInt16 → List Nat) (f : Nat → Int) (n : Nat) :
    -- The statement holds for every list `cs` of part types.
    ∀ (cs : List UInt16),
    -- The run of each part has `n` entries.
    (∀ c ∈ cs, (run c).length = n) → ∀ rows : List (List Int),
    -- The rows are built part by part, from the last part to the first.
    rows = cs.foldr (fun type rows => List.zipWith (fun (start : Nat) row => f start :: row)
      (run type) rows) (List.replicate n []) →
    -- There are `n` rows.
    rows.length = n ∧ ∀ i, i < n →
      -- Each row has one entry per part.
      ∃ row, rows[i]? = some row ∧ row.length = cs.length ∧
      -- Entry `k` of row `i` comes from entry `i` of the run of part `k`.
      ∀ k (hk : k < cs.length), row[k]? = ((run cs[k])[i]?).map f
  | [], _, rows, hr => by
    subst hr
    refine ⟨by simp, fun i hi => ⟨[], by simp [hi], rfl, fun k hk => absurd hk (by simp)⟩⟩
  | c :: cs, h, rows, hr => by
    obtain ⟨hl, hs⟩ := foldr_rows run f n cs (fun x hx => h x (by simp [hx])) _ rfl
    have hc := h c (by simp)
    subst hr
    simp only [List.foldr_cons]
    refine ⟨by simp [List.length_zipWith, hl, hc], fun i hi => ?_⟩
    obtain ⟨row, hrow, hlen, hk⟩ := hs i hi
    obtain ⟨st, hst⟩ : ∃ st, (run c)[i]? = some st :=
      Option.isSome_iff_exists.mp (by simp [hc, hi])
    refine ⟨f st :: row, ?_, by simp [hlen], fun k hk' => ?_⟩
    · rw [List.getElem?_zipWith, hst, hrow]
    · cases k with
      | zero => simp [hst]
      | succ k => simpa using hk k (by simpa using hk')

/-- The list of the parts that an index names tells which parts a file holds. -/
private theorem componentTypes_inj :
    ∀ {r t p r' t' p' : Bool}, componentTypes r t p = componentTypes r' t' p' →
      r = r' ∧ t = t' ∧ p = p' := by
  decide

/-- An index names 2 to 5 parts. -/
private theorem length_componentTypes (r t p : Bool) :
    2 ≤ (componentTypes r t p).length ∧ (componentTypes r t p).length ≤ 5 := by
  cases r <;> cases t <;> cases p <;> decide

/-- A place in rows of one length, joined, is a place in one row. -/
private theorem getElem?_flatten_mul_add {α : Type} {c : Nat} :
    -- The statement holds for every list `rows` of rows.
    ∀ (rows : List (List α)),
    -- Every row has `c` entries.
    (∀ r ∈ rows, r.length = c) →
    -- For each row index `i`, the place `k` is less than the row width `c`.
    ∀ i k, k < c →
    -- Place `c * i + k` of the joined rows is place `k` of row `i`.
    rows.flatten[c * i + k]? = (rows[i]?).bind (·[k]?)
  | [], _, i, k, _ => by simp
  | r :: rs, h, i, k, hk => by
    have hr := h r (by simp)
    cases i with
    | zero =>
      rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega)]
      simp
    | succ i =>
      rw [List.flatten_cons, List.getElem?_append_right (by rw [hr, Nat.mul_succ]; omega),
        show c * (i + 1) + k - r.length = c * i + k by rw [hr, Nat.mul_succ]; omega,
        getElem?_flatten_mul_add rs (fun x hx => h x (by simp [hx])) i k hk]
      simp

/-- An offset in the range of 8 signed bytes reads back from its two's complement. -/
private theorem toInt_ofNat_toNat_emod {x : Int} (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    (BitVec.ofNat 64 (x % 2 ^ 64).toNat).toInt = x := by
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat]
  have h0 : 0 ≤ x % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h3 : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  have e : (((x % 2 ^ 64).toNat % 2 ^ 64 : Nat) : Int) = x % 2 ^ 64 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, Int.bmod_def]
  omega

/-- The data that the writer gives reads back as the dynamic index, for numbers that fit.

The index names 2 to 5 parts, and each block has one offset per part. -/
theorem readDynamicIndex_encodeDynamicIndex {index : DynamicIndex}
    (hstart : index.startingNumber < 2 ^ 64) (hlo : 2 ≤ index.componentCount)
    (hhi : index.componentCount ≤ 5)
    (hrows : ∀ r ∈ index.offsets, r.length = index.componentCount)
    (hn : index.offsets.length < 2 ^ 64)
    (hrange : ∀ r ∈ index.offsets, ∀ o ∈ r, -2 ^ 63 ≤ o ∧ o < 2 ^ 63) :
    readDynamicIndex (encodeDynamicIndex index) = .ok index := by
  obtain ⟨s, c, offs⟩ := index
  dsimp only at *
  -- The data is the words of the first number, the offsets, the component count and the count.
  generalize hO : offs.flatten.map (fun o => (o % 2 ^ 64).toNat) = O
  have hdata : encodeDynamicIndex ⟨s, c, offs⟩ =
      ⟨(([s] ++ O ++ [c, offs.length]).flatMap E2store.uint64Bytes).toArray⟩ := by
    rw [← hO]
    simp only [encodeDynamicIndex, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_map, List.append_assoc]
    rfl
  have hOlen : O.length = c * offs.length := by
    rw [← hO, List.length_map, List.flatten_eq_flatMap,
      Base.length_flatMap_eq_mul (f := id) hrows]
  have hOb : ∀ x ∈ O, x < 2 ^ 64 := by
    intro x hx
    rw [← hO] at hx
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hx
    have := Int.emod_lt_of_pos o (by decide : (0 : Int) < 2 ^ 64)
    omega
  have hLen : ([s] ++ O ++ [c, offs.length]).length = 3 + c * offs.length := by
    simp [hOlen]; omega
  have hLb : ∀ x ∈ [s] ++ O ++ [c, offs.length], x < 2 ^ 64 := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | hx) | rfl | rfl
    · exact hstart
    · exact hOb x hx
    · omega
    · exact hn
  -- Word `j` of the data reads back, 8 bytes from `8 j`.
  have rd : ∀ j (hj : j < ([s] ++ O ++ [c, offs.length]).length),
      Ssz.readUint (encodeDynamicIndex ⟨s, c, offs⟩) (8 * j) 8 =
        ([s] ++ O ++ [c, offs.length])[j] := by
    intro j hj
    rw [hdata]
    exact E2store.readUint_flatMap_uint64Bytes hj hLb
  have hsize : (encodeDynamicIndex ⟨s, c, offs⟩).size = 24 + 8 * (c * offs.length) := by
    rw [size_encodeDynamicIndex]
    exact congrArg (fun n => 24 + 8 * n) (by simpa only [← hO, List.length_map] using hOlen)
  have rdn := rd (2 + c * offs.length) (by omega)
  have rdc := rd (1 + c * offs.length) (by omega)
  have rd0 := rd 0 (by omega)
  have e_n : ([s] ++ O ++ [c, offs.length])[2 + c * offs.length]'(by omega) = offs.length := by
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_singleton, hOlen,
      show 2 + c * offs.length - (1 + c * offs.length) = 1 by omega]
    rfl
  have e_c : ([s] ++ O ++ [c, offs.length])[1 + c * offs.length]'(by omega) = c := by
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_singleton, hOlen, Nat.sub_self]
    rfl
  have e_s : ([s] ++ O ++ [c, offs.length])[0]'(by omega) = s := by
    simp
  rw [e_n] at rdn
  rw [e_c] at rdc
  rw [e_s, Nat.mul_zero] at rd0
  have hs8 : (encodeDynamicIndex ⟨s, c, offs⟩).size - 8 = 8 * (2 + c * offs.length) := by omega
  have hs16 : (encodeDynamicIndex ⟨s, c, offs⟩).size - 16 = 8 * (1 + c * offs.length) := by
    omega
  unfold readDynamicIndex
  rw [hs8, hs16, rdn, rdc]
  simp only [↓reduceIte, show ¬(c < 2 ∨ 5 < c) by omega, hsize, ne_eq, not_true_eq_false]
  rw [ite_eq_right (by omega), rd0]
  refine congrArg (fun o => (Except.ok ⟨s, c, o⟩ : Except EreError DynamicIndex)) ?_
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  refine List.ext_getElem (by simp [hrows _ (List.getElem_mem hi')]) fun k hk hk' => ?_
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_map, List.getElem_range]
  have hkc : k < c := by simpa using hk
  have hflat := getElem?_flatten_mul_add offs hrows i k hkc
  rw [List.getElem?_eq_getElem hi'] at hflat
  simp only [Option.bind_some] at hflat
  rw [List.getElem?_eq_getElem hk'] at hflat
  have hidx : c * i + k < O.length := by
    rw [hOlen]
    calc c * i + k < c * i + c := by omega
      _ = c * (i + 1) := by rw [Nat.mul_succ]
      _ ≤ c * offs.length := Nat.mul_le_mul_left _ hi
  have hrdj := rd (1 + (c * i + k)) (by omega)
  have hOget : O[c * i + k] = (offs[i][k] % 2 ^ 64).toNat := by
    have : O[c * i + k]? = some (offs[i][k] % 2 ^ 64).toNat := by
      rw [← hO, List.getElem?_map, hflat]
      rfl
    rw [List.getElem?_eq_getElem hidx] at this
    exact Option.some.inj this
  have hL : ([s] ++ O ++ [c, offs.length])[1 + (c * i + k)]'(by omega) = O[c * i + k] := by
    rw [List.getElem_append_left (by simp; omega)]
    simp only [List.singleton_append, Nat.add_comm 1 (c * i + k), List.getElem_cons_succ]
  unfold E2store.readInt64
  rw [show 8 + 8 * (c * i + k) = 8 * (1 + (c * i + k)) by omega, hrdj, hL, hOget]
  have hb := hrange _ (List.getElem_mem hi') _ (List.getElem_mem hk')
  exact toInt_ofNat_toNat_emod hb.1 hb.2

/-- Each number of an index that reads is the 8-byte word of its data at a fixed position. -/
private theorem readDynamicIndex_words {data : ByteArray} {index : DynamicIndex}
    -- The data reads as the index.
    (h : readDynamicIndex data = .ok index) :
    -- The first number is the word at byte 0.
    index.startingNumber = Ssz.readUint data 0 8 ∧
      -- The count of parts is the word before the last.
      index.componentCount = Ssz.readUint data (data.size - 16) 8 ∧
      -- The count of blocks is the last word.
      index.offsets.length = Ssz.readUint data (data.size - 8) 8 ∧
      -- Offset `k` of block `i` is the signed word at byte `8 + 8 (c i + k)`, for `c` parts.
      ∀ i < index.offsets.length, ∀ k < index.componentCount,
        (index.offsets[i]?).bind (fun row => row[k]?) =
          some (E2store.readInt64 data (8 + 8 * (index.componentCount * i + k))) := by
  unfold readDynamicIndex at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  -- The two counts stay names, so that no step reads the bytes.
  generalize Ssz.readUint data (data.size - 16) 8 = c at h ⊢
  generalize Ssz.readUint data (data.size - 8) 8 = n at h ⊢
  obtain rfl := Except.ok.inj h
  simp only [List.length_map, List.length_range]
  refine ⟨True.intro, True.intro, True.intro, fun i hi k hk => ?_⟩
  simp only [List.getElem?_map, List.getElem?_range, hi, hk, Option.map_some, Option.bind_some]

/-- Two byte arrays of `8 count` bytes that agree on each 8-byte word are equal. -/
private theorem eq_of_readUint_eight {a b : ByteArray} {count : Nat}
    (sa : a.size = 8 * count) (sb : b.size = 8 * count)
    (words : ∀ i < count, Ssz.readUint a (8 * i) 8 = Ssz.readUint b (8 * i) 8) :
    a = b := by
  -- Each array is its words written back, and the words agree.
  have whole (x : ByteArray) (size : x.size = 8 * count) := E2store.extract_eq_flatMap x 0 count
    (by omega)
  have ea := whole a sa
  have eb := whole b sb
  rw [Nat.zero_add, ← sa, ByteArray.extract_zero_size] at ea
  rw [Nat.zero_add, ← sb, ByteArray.extract_zero_size] at eb
  refine ByteArray.ext (Array.ext' (ea.trans (eb.trans ?_).symm))
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun i mem => ?_)
  simp only [Nat.zero_add, words i (List.mem_range.mp mem)]

/-- Two byte arrays that read as the same dynamic index are equal. -/
private theorem readDynamicIndex_inj {data other : ByteArray} {index : DynamicIndex}
    (first : readDynamicIndex data = .ok index) (second : readDynamicIndex other = .ok index) :
    data = other := by
  obtain ⟨positive, -, -, size⟩ := readDynamicIndex_size first
  obtain ⟨-, -, -, size'⟩ := readDynamicIndex_size second
  obtain ⟨start, components, count, cell⟩ := readDynamicIndex_words first
  obtain ⟨start', components', count', cell'⟩ := readDynamicIndex_words second
  let body := index.componentCount * index.offsets.length
  have sizeEq : data.size = other.size := size.trans size'.symm
  -- The data is `body + 3` words: the first number, the offsets, and the two counts.
  apply eq_of_readUint_eight (count := body + 3) (by omega) (by omega)
  intro w bound
  by_cases head : w = 0
  · subst w
    simpa using start.symm.trans start'
  by_cases tail : w = body + 2
  · rw [show 8 * w = data.size - 8 by omega]
    exact count.symm.trans (by simpa [sizeEq] using count')
  by_cases prev : w = body + 1
  · rw [show 8 * w = data.size - 16 by omega]
    exact components.symm.trans (by simpa [sizeEq] using components')
  -- Word `w` is offset `q % c` of block `q / c`, for `q = w - 1` and `c` parts per block.
  let q := w - 1
  have rowLt : q / index.componentCount < index.offsets.length :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; omega)
  have colLt : q % index.componentCount < index.componentCount := Nat.mod_lt _ (by omega)
  have off : 8 + 8 * (index.componentCount * (q / index.componentCount) +
      q % index.componentCount) = 8 * w := by
    rw [Nat.div_add_mod]
    omega
  have sameCell := Option.some.inj ((cell _ rowLt _ colLt).symm.trans (cell' _ rowLt _ colLt))
  rw [off] at sameCell
  rw [← E2store.readInt64_emod data, ← E2store.readInt64_emod other, sameCell]

/-- Data reads as a dynamic index exactly when the index is valid and the writer gives the data.

A valid index has numbers that fit in `uint64` and offsets that fit in `int64`.

It also has 2 to 5 parts per block, and one offset per part in each block. -/
theorem readDynamicIndex_eq_ok_iff {data : ByteArray} {index : DynamicIndex} :
    -- The data reads as the index exactly when the facts below hold.
    readDynamicIndex data = .ok index ↔
      -- The first number is below `2^64`.
      index.startingNumber < 2 ^ 64 ∧
        -- Each block has 2 to 5 parts.
        2 ≤ index.componentCount ∧ index.componentCount ≤ 5 ∧
        -- Each block has one offset per part.
        (∀ r ∈ index.offsets, r.length = index.componentCount) ∧
        -- The count of blocks is below `2^64`.
        index.offsets.length < 2 ^ 64 ∧
        -- Each offset lies in `[-2^63, 2^63)`.
        (∀ r ∈ index.offsets, ∀ o ∈ r, -2 ^ 63 ≤ o ∧ o < 2 ^ 63) ∧
        -- The data is the 8-byte words that the writer gives the index.
        data = encodeDynamicIndex index := by
  constructor
  · intro h
    obtain ⟨lo, hi, rows, -⟩ := readDynamicIndex_size h
    obtain ⟨start, count, range⟩ := readDynamicIndex_bounds h
    exact ⟨start, lo, hi, rows, count, range,
      readDynamicIndex_inj h (readDynamicIndex_encodeDynamicIndex start lo hi rows count range)⟩
  · rintro ⟨start, lo, hi, rows, count, range, rfl⟩
    exact readDynamicIndex_encodeDynamicIndex start lo hi rows count range

/-- The bytes of contents that the reader read, written again, read back with these contents.

Only the offsets change, to those of some runs of records that the writer makes of the blocks.

If the written file has fewer than `2^63` bytes, each offset fits in 8 signed bytes. -/
private theorem decodeEre_encodeEre_runs {bytes out : ByteArray} {ere : Ere}
    (decoded : decodeEre bytes = .ok ere) (written : encodeEre ere = .ok out)
    (fits : out.size < 2 ^ 63) :
    ∃ runs, ereRuns ere.blocks = .ok runs ∧
      decodeEre out = .ok { ere with offsets := ereOffsets ere runs } := by
  unfold encodeEre ereRuns ereOffsets ereFrontRecords EreRuns.components at written
  simp only [decodeEre_startingNumber_lt decoded, ↓reduceIte, bind, Except.bind] at written
  rcases hPr : ereProofRecords 0 ere.blocks with e | P'
  · simp [hPr] at written
  rw [hPr] at written
  simp only [pure, Except.pure] at written
  -- What the reader found in the file.
  obtain ⟨parts, hrb⟩ := decodeEre_readBlocks decoded
  obtain ⟨hnpos, hnmax, hsn, -, -⟩ := decodeEre_blocks_length decoded
  have hstart := decodeEre_startingNumber_lt decoded
  have hcm := decodeEre_checkMerge decoded
  have tO : ∀ r ∈ ere.others, r.type ∉ ERE_TYPES := fun r hr => decodeEre_others decoded hr
  -- Every block holds the parts that the first block holds, and the index names those parts.
  obtain ⟨r0, t0, p0, hcomp, hflags⟩ : ∃ r0 t0 p0 : Bool,
      ere.components = componentTypes r0 t0 p0 ∧ ∀ b ∈ ere.blocks,
        b.receipts.isSome = r0 ∧ b.totalDifficulty.isSome = t0 ∧ b.proof.isSome = p0 := by
    have h0 := decodeEre_components decoded (List.getElem_mem hnpos)
    exact ⟨_, _, _, h0, fun b hb =>
      componentTypes_inj ((decodeEre_components decoded hb).symm.trans h0)⟩
  generalize hHg : List.map (fun block =>
    (⟨COMPRESSED_HEADER, Networking.Snappy.encodeFrames block.header⟩ : E2store.Record))
    ere.blocks = H' at written
  generalize hBg : List.map (fun block =>
    (⟨COMPRESSED_BODY, Networking.Snappy.encodeFrames block.body⟩ : E2store.Record))
    ere.blocks = B' at written
  generalize hRg : List.filterMap (fun block => block.receipts.map fun receipts =>
    (⟨COMPRESSED_SLIM_RECEIPTS, Networking.Snappy.encodeFrames receipts⟩ : E2store.Record))
    ere.blocks = R' at written
  generalize hTg : List.filterMap (fun block => block.totalDifficulty.map fun td =>
    (⟨TOTAL_DIFFICULTY, ⟨(Base.ByteOrder.toLE 32 td.toNat).toArray⟩⟩ : E2store.Record))
    ere.blocks = T' at written
  generalize hAg : List.map (fun root =>
    (⟨ACCUMULATOR, ⟨root.toArray⟩⟩ : E2store.Record)) ere.accumulator.toList = A' at written
  generalize hFg : ((⟨E2store.VERSION, .empty⟩ : E2store.Record) :: H' ++ B' ++ R' ++ P' ++
    T' ++ ere.others ++ A') = front at written
  generalize hIg : encodeDynamicIndex _ = idxData at written
  have hne : ere.blocks ≠ [] := List.ne_nil_of_length_pos hnpos
  have hUnif (flag : Bool) (g : EreBlock → Bool) (hg : ∀ b ∈ ere.blocks, g b = flag) :
      (∀ b ∈ ere.blocks, g b = true) ∨ (∀ b ∈ ere.blocks, g b = false) := by
    cases flag
    · exact Or.inr hg
    · exact Or.inl hg
  have hur := hUnif r0 (fun b => b.receipts.isSome) fun b hb => (hflags b hb).1
  have htu := hUnif t0 (fun b => b.totalDifficulty.isSome) fun b hb => (hflags b hb).2.1
  have hpu := hUnif p0 (fun b => b.proof.isSome) fun b hb => (hflags b hb).2.2
  have hur' : (∀ b ∈ ere.blocks, b.receipts.isSome) ∨
      ∀ b ∈ ere.blocks, b.receipts = none := by
    simpa using hur
  have htu' : (∀ b ∈ ere.blocks, b.totalDifficulty.isSome) ∨
      ∀ b ∈ ere.blocks, b.totalDifficulty = none := by simpa using htu
  have hpu' : (∀ b ∈ ere.blocks, b.proof.isSome) ∨ ∀ b ∈ ere.blocks, b.proof = none := by
    simpa using hpu
  have hH'l : H'.length = ere.blocks.length := by rw [← hHg]; simp
  have hB'l : B'.length = ere.blocks.length := by rw [← hBg]; simp
  have hR'l : R' = [] ∨ R'.length = ere.blocks.length := by
    rw [← hRg]
    exact filterMap_length_or _ _ (by simpa using hur')
  have hT'l : T' = [] ∨ T'.length = ere.blocks.length := by
    rw [← hTg]
    exact filterMap_length_or _ _ (by simpa using htu')
  have hP'l : P' = [] ∨ P'.length = ere.blocks.length := by
    rcases hpu' with hs | hn
    · exact Or.inr (ereProofRecords_some _ _ _ hs hPr).1
    · have := ereProofRecords_none _ 0 hn
      rw [this] at hPr
      exact Or.inl (Except.ok.inj hPr).symm
  -- A part is in the file exactly when the blocks hold it.
  have hRe : R'.isEmpty = !r0 := by
    rw [← hRg, filterMap_isEmpty _ _ r0 (fun b hb => by simpa using (hflags b hb).1) hne]
  have hTe : T'.isEmpty = !t0 := by
    rw [← hTg, filterMap_isEmpty _ _ t0 (fun b hb => by simpa using (hflags b hb).2.1) hne]
  have hPe : P'.isEmpty = !p0 := by
    have hb0 := (hflags _ (List.getElem_mem hnpos)).2.2
    rcases hpu' with hs | hn
    · have hl := (ereProofRecords_some _ _ _ hs hPr).1
      have h1 : P'.isEmpty = false := by
        cases P' with
        | nil => simp at hl; omega
        | cons => rfl
      rw [h1, ← hb0, hs _ (List.getElem_mem hnpos)]
      rfl
    · have := ereProofRecords_none _ 0 hn
      rw [this] at hPr
      obtain rfl := (Except.ok.inj hPr).symm
      rw [← hb0, hn _ (List.getElem_mem hnpos)]
      rfl
  -- The writer names the parts that the reader named.
  have hcomp' : componentTypes (!R'.isEmpty) (!T'.isEmpty) (!P'.isEmpty) = ere.components := by
    rw [hRe, hTe, hPe, hcomp]
    simp only [Bool.not_not]
  rw [hcomp'] at hIg
  obtain ⟨hsizes, hout⟩ := E2store.encode_eq_ok_iff.mp (Base.mapError_ok_iff.mp written)
  -- The size of the written bytes: the records before the index, then the index record.
  have hsize : out.size = E2store.encodedSize front + 8 + idxData.size := by
    rw [E2store.size_of_encode_eq_ok (Base.mapError_ok_iff.mp written)]
    simp only [E2store.encodedSize_append, E2store.encodedSize_cons, E2store.encodedSize_nil]
    omega
  have hfront' : front = ⟨E2store.VERSION, .empty⟩ :: (H' ++ (B' ++ (R' ++ (P' ++ (T' ++
      (ere.others ++ A')))))) := by
    rw [← hFg]
    simp
  have hRlen : r0 = true → R'.length = ere.blocks.length := by
    intro h
    rcases hR'l with h' | h'
    · rw [h', h] at hRe
      cases hRe
    · exact h'
  have hTlen : t0 = true → T'.length = ere.blocks.length := by
    intro h
    rcases hT'l with h' | h'
    · rw [h', h] at hTe
      cases hTe
    · exact h'
  have hPlen : p0 = true → P'.length = ere.blocks.length := by
    intro h
    rcases hP'l with h' | h'
    · rw [h', h] at hPe
      cases hPe
    · exact h'
  have hfrontLen : front.length = 1 + (H'.length + (B'.length + (R'.length + (P'.length +
      (T'.length + (ere.others.length + A'.length)))))) := by
    rw [hfront']
    simp
    omega
  obtain ⟨first, hfirst⟩ : ∃ first : UInt16 → Nat, first = fun type =>
      if type = COMPRESSED_HEADER then 1
      else if type = COMPRESSED_BODY then 1 + ere.blocks.length
      else if type = COMPRESSED_SLIM_RECEIPTS then 1 + 2 * ere.blocks.length
      else if type = PROOF then 1 + 2 * ere.blocks.length + R'.length
      else 1 + 2 * ere.blocks.length + R'.length + P'.length := ⟨_, rfl⟩
  obtain ⟨run, hrun⟩ : ∃ run : UInt16 → List Nat, run = fun type =>
      if type = COMPRESSED_HEADER then E2store.recordStarts 8 H'
      else if type = COMPRESSED_BODY then
        E2store.recordStarts (8 + E2store.encodedSize H') B'
      else if type = COMPRESSED_SLIM_RECEIPTS then
        E2store.recordStarts (8 + E2store.encodedSize H' +
          E2store.encodedSize B') R'
      else if type = PROOF then
        E2store.recordStarts (8 + E2store.encodedSize H' +
          E2store.encodedSize B' +
          E2store.encodedSize R') P'
      else
        E2store.recordStarts (8 + E2store.encodedSize H' +
          E2store.encodedSize B' +
          E2store.encodedSize R' +
          E2store.encodedSize P') T' := ⟨_, rfl⟩
  have hfs : E2store.recordStarts 0 front = 0 :: E2store.recordStarts 8
      (H' ++ (B' ++ (R' ++ (P' ++ (T' ++ (ere.others ++ A')))))) := by
    rw [hfront', E2store.recordStarts_cons]
    rfl
  -- The run of a part has one start per block, and each is a position of a record before the index.
  have hcase : ∀ c ∈ ere.components, (run c).length = ere.blocks.length ∧
      first c + ere.blocks.length ≤ front.length ∧
      ∀ i, i < ere.blocks.length → (run c)[i]? = (E2store.recordStarts 0 front)[first c + i]? := by
    intro c hc
    have hmem : c ∈ componentTypes r0 t0 p0 := by
      rw [← hcomp]; exact hc
    rcases mem_componentTypes hmem with h | h | ⟨h, hr⟩ | ⟨h, ht⟩ | ⟨h, hp⟩
    · subst h
      have e : run COMPRESSED_HEADER = E2store.recordStarts 8 H' := by simp [hrun]
      have f : first COMPRESSED_HEADER = 1 := by simp [hfirst]
      rw [e, f]
      refine ⟨by simp [hH'l], by omega, fun i hi => ?_⟩
      rw [hfs, Nat.add_comm 1 i, List.getElem?_cons_succ,
        E2store.getElem?_recordStarts_append_left _ _ _ (by omega)]
    · subst h
      have e : run COMPRESSED_BODY = E2store.recordStarts
          (8 + E2store.encodedSize H') B' := by
        simp [hrun, COMPRESSED_HEADER, COMPRESSED_BODY]
      have f : first COMPRESSED_BODY = 1 + ere.blocks.length := by
        simp [hfirst, COMPRESSED_HEADER, COMPRESSED_BODY]
      rw [e, f]
      refine ⟨by simp [hB'l], by omega, fun i hi => ?_⟩
      rw [hfs, show 1 + ere.blocks.length + i = (H'.length + i) + 1 by omega,
        List.getElem?_cons_succ, E2store.getElem?_recordStarts_append_right,
        E2store.getElem?_recordStarts_append_left _ _ _ (by omega)]
    · subst h
      have := hRlen hr
      have e : run COMPRESSED_SLIM_RECEIPTS = E2store.recordStarts
          (8 + E2store.encodedSize H' +
            E2store.encodedSize B') R' := by
        simp [hrun, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_SLIM_RECEIPTS]
      have f : first COMPRESSED_SLIM_RECEIPTS = 1 + 2 * ere.blocks.length := by
        simp [hfirst, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_SLIM_RECEIPTS]
      rw [e, f]
      refine ⟨by simp [this], by omega, fun i hi => ?_⟩
      have hl : (H' ++ B').length = 1 + 2 * ere.blocks.length - 1 := by simp; omega
      rw [hfs, show 1 + 2 * ere.blocks.length + i = ((H' ++ B').length + i) + 1 by simp; omega,
        List.getElem?_cons_succ,
        show H' ++ (B' ++ (R' ++ (P' ++ (T' ++ (ere.others ++ A'))))) =
          (H' ++ B') ++ (R' ++ (P' ++ (T' ++ (ere.others ++ A')))) by simp,
        E2store.getElem?_recordStarts_append_right,
        E2store.getElem?_recordStarts_append_left _ _ _ (by omega)]
      simp [Nat.add_assoc]
    · subst h
      have := hTlen ht
      have e : run TOTAL_DIFFICULTY = E2store.recordStarts
          (8 + E2store.encodedSize H' +
            E2store.encodedSize B' +
            E2store.encodedSize R' +
            E2store.encodedSize P') T' := by
        simp [hrun, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_SLIM_RECEIPTS, PROOF,
          TOTAL_DIFFICULTY]
      have f : first TOTAL_DIFFICULTY =
          1 + 2 * ere.blocks.length + R'.length + P'.length := by
        simp [hfirst, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_SLIM_RECEIPTS, PROOF,
          TOTAL_DIFFICULTY]
      rw [e, f]
      refine ⟨by simp [this], by omega, fun i hi => ?_⟩
      rw [hfs, show 1 + 2 * ere.blocks.length + R'.length + P'.length + i =
          ((H' ++ B' ++ R' ++ P').length + i) + 1 by simp; omega,
        List.getElem?_cons_succ,
        show H' ++ (B' ++ (R' ++ (P' ++ (T' ++ (ere.others ++ A'))))) =
          (H' ++ B' ++ R' ++ P') ++ (T' ++ (ere.others ++ A')) by simp,
        E2store.getElem?_recordStarts_append_right,
        E2store.getElem?_recordStarts_append_left _ _ _ (by omega)]
      simp [Nat.add_assoc]
    · subst h
      have := hPlen hp
      have e : run PROOF = E2store.recordStarts
          (8 + E2store.encodedSize H' +
            E2store.encodedSize B' +
            E2store.encodedSize R') P' := by
        simp [hrun, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_SLIM_RECEIPTS, PROOF]
      have f : first PROOF = 1 + 2 * ere.blocks.length + R'.length := by
        simp [hfirst, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_SLIM_RECEIPTS, PROOF]
      rw [e, f]
      refine ⟨by simp [this], by omega, fun i hi => ?_⟩
      rw [hfs, show 1 + 2 * ere.blocks.length + R'.length + i =
          ((H' ++ B' ++ R').length + i) + 1 by simp; omega,
        List.getElem?_cons_succ,
        show H' ++ (B' ++ (R' ++ (P' ++ (T' ++ (ere.others ++ A'))))) =
          (H' ++ B' ++ R') ++ (P' ++ (T' ++ (ere.others ++ A'))) by simp,
        E2store.getElem?_recordStarts_append_right,
        E2store.getElem?_recordStarts_append_left _ _ _ (by omega)]
      simp [Nat.add_assoc]
  -- The offsets of the index: the runs of the parts, side by side, from the start of the index.
  obtain ⟨offs, hoffs'⟩ : ∃ offs : List (List Int), offs = ere.components.foldr
      (fun type rows => List.zipWith (fun (start : Nat) row =>
        ((start : Int) - (E2store.encodedSize front : Nat)) :: row)
        (run type) rows) (List.replicate ere.blocks.length []) := ⟨_, rfl⟩
  have hidx : encodeDynamicIndex ⟨ere.startingNumber, ere.components.length, offs⟩ =
      idxData := by
    rw [hoffs', hrun]
    exact hIg
  obtain ⟨hol', hrw⟩ := foldr_rows run
    (fun start => (start : Int) - (E2store.encodedSize front : Nat))
    ere.blocks.length ere.components (fun c hc => (hcase c hc).1) offs hoffs'
  -- The index that the writer made reads back as itself.
  obtain ⟨hlo, hhi⟩ : 2 ≤ ere.components.length ∧ ere.components.length ≤ 5 := by
    rw [hcomp]
    exact length_componentTypes r0 t0 p0
  have hrows : ∀ r ∈ offs, r.length = ere.components.length := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨row, hrow, hlen, -⟩ := hrw i (by
      have := (List.getElem?_eq_some_iff.mp hi).1
      omega)
    rw [hrow] at hi
    cases hi
    exact hlen
  have hrange : ∀ r ∈ offs, ∀ o ∈ r, -2 ^ 63 ≤ o ∧ o < 2 ^ 63 := by
    intro r hr o ho
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hi' : i < ere.blocks.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      omega
    obtain ⟨row, hrow, hlen, hk⟩ := hrw i hi'
    rw [hrow] at hi
    cases hi
    obtain ⟨k, hko⟩ := List.mem_iff_getElem?.mp ho
    have hkc : k < ere.components.length := by
      have := (List.getElem?_eq_some_iff.mp hko).1
      omega
    rw [hk k hkc] at hko
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp hko
    obtain ⟨-, -, hrf⟩ := hcase _ (List.getElem_mem hkc)
    rw [hrf i hi'] at hst
    have h1 := E2store.le_of_mem_recordStarts front 0 st (List.mem_of_getElem? hst)
    omega
  have hn64 : offs.length < 2 ^ 64 := by
    have : ere.blocks.length ≤ 8192 := hnmax
    rw [hol']
    omega
  have hread : readDynamicIndex idxData =
      .ok ⟨ere.startingNumber, ere.components.length, offs⟩ := by
    rw [← hidx]
    refine readDynamicIndex_encodeDynamicIndex hstart (by dsimp only; omega)
      (by dsimp only; omega) hrows hn64 hrange

  obtain ⟨idxRec, hidxRec⟩ : ∃ r : E2store.Record, r = ⟨DYNAMIC_BLOCK_INDEX, idxData⟩ :=
    ⟨_, rfl⟩
  rw [← hidxRec] at hsizes hout written
  have tH' : ∀ r ∈ H', r.type = COMPRESSED_HEADER := by
    intro r hr
    rw [← hHg] at hr
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hr
    rfl
  have tB' : ∀ r ∈ B', r.type = COMPRESSED_BODY := by
    intro r hr
    rw [← hBg] at hr
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hr
    rfl
  have tR' : ∀ r ∈ R', r.type = COMPRESSED_SLIM_RECEIPTS := by
    intro r hr
    rw [← hRg] at hr
    obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp hr
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    rfl
  have tT' : ∀ r ∈ T', r.type = TOTAL_DIFFICULTY := by
    intro r hr
    rw [← hTg] at hr
    obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp hr
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    rfl
  have tP' : ∀ r ∈ P', r.type = PROOF := ereProofRecords_type _ _ _ hPr
  have tA' : ∀ r ∈ A', r.type = ACCUMULATOR := by
    intro r hr
    rw [← hAg] at hr
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    rfl
  have hdec := E2store.decode_encode (Base.mapError_ok_iff.mp written)
  have hfile : E2store.decodeFile out = .ok (front ++ [idxRec]) := by
    refine E2store.decodeFile_eq_ok_iff.mpr ⟨hdec, ?_, fun r hr ht => ?_⟩
    · rw [hfront']
      simp
    · rw [hfront'] at hr
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hr
      rcases hr with hv | (hh | hb | hrr | hp | ht' | ho | ha) | hi | hnil
      · rw [hv]; rfl
      · rw [tH' r hh] at ht
        exact absurd ht (by decide)
      · rw [tB' r hb] at ht
        exact absurd ht (by decide)
      · rw [tR' r hrr] at ht
        exact absurd ht (by decide)
      · rw [tP' r hp] at ht
        exact absurd ht (by decide)
      · rw [tT' r ht'] at ht
        exact absurd ht (by decide)
      · exact absurd (by rw [ht]; decide) (tO r ho)
      · rw [tA' r ha] at ht
        exact absurd ht (by decide)
      · rw [hi, hidxRec] at ht
        exact absurd ht (by decide : DYNAMIC_BLOCK_INDEX ≠ E2store.VERSION)
      · exact absurd hnil (List.not_mem_nil)
  have hdrop : (front ++ [idxRec]).drop 1 = (H' ++ (B' ++ (R' ++ (P' ++ (T' ++
      (ere.others ++ A')))))) ++ [idxRec] := by
    rw [hfront']
    simp
  have hsplit : E2store.splitLast ((front ++ [idxRec]).drop 1) =
      some ((H' ++ (B' ++ (R' ++ (P' ++ (T' ++ (ere.others ++ A')))))), idxRec) := by
    rw [hdrop]
    exact E2store.splitLast_eq_some_iff.mpr rfl
  have hidxty : idxRec.type = DYNAMIC_BLOCK_INDEX := by rw [hidxRec]
  have hXnot : ∀ r ∈ H' ++ (B' ++ (R' ++ (P' ++ (T' ++ ere.others)))),
      r.type ≠ ACCUMULATOR := by
    intro r hr
    simp only [List.mem_append] at hr
    rcases hr with h | h | h | h | h | h
    · rw [tH' r h]; decide
    · rw [tB' r h]; decide
    · rw [tR' r h]; decide
    · rw [tP' r h]; decide
    · rw [tT' r h]; decide
    · exact fun ht => tO r h (by rw [ht]; decide)
  have hH'ne : H' ≠ [] := by
    intro h
    simp [h] at hH'l
    omega
  obtain ⟨rest, last, hsp, hres⟩ : ∃ rest last, E2store.splitLast (H' ++ (B' ++ (R' ++ (P' ++
      (T' ++ (ere.others ++ A')))))) = some (rest, last) ∧
      (if last.type = ACCUMULATOR then (rest, some last)
        else (H' ++ (B' ++ (R' ++ (P' ++ (T' ++ (ere.others ++ A'))))), none)) =
      (H' ++ (B' ++ (R' ++ (P' ++ (T' ++ ere.others)))), A'.head?) := by
    cases hac : ere.accumulator with
    | none =>
      have hA' : A' = [] := by rw [← hAg, hac]; rfl
      subst hA'
      rcases hsp : E2store.splitLast (H' ++ (B' ++ (R' ++ (P' ++ (T' ++ (ere.others ++ [])))))) with
        _ | ⟨rest, last⟩
      · exact absurd (E2store.splitLast_eq_none_iff.mp hsp) (by simp [hH'ne])
      · have hl := E2store.splitLast_eq_some hsp
        have hm : last ∈ H' ++ (B' ++ (R' ++ (P' ++ (T' ++ ere.others)))) := by
          have : last ∈ H' ++ (B' ++ (R' ++ (P' ++ (T' ++ (ere.others ++ []))))) := by
            rw [hl]; simp
          simpa using this
        refine ⟨rest, last, rfl, ?_⟩
        rw [ite_eq_right (hXnot last hm)]
        simp
    | some root =>
      have hA' : A' = [⟨ACCUMULATOR, ⟨root.toArray⟩⟩] := by rw [← hAg, hac]; rfl
      subst hA'
      refine ⟨H' ++ (B' ++ (R' ++ (P' ++ (T' ++ ere.others)))),
        ⟨ACCUMULATOR, ⟨root.toArray⟩⟩, E2store.splitLast_eq_some_iff.mpr (by simp), ?_⟩
      simp
  have e5 : takeRun TOTAL_DIFFICULTY (T' ++ ere.others) = (T', ere.others) :=
    takeRun_run tT' fun r hr ht => tO r hr (by rw [ht]; decide)
  have e4 : takeRun PROOF (P' ++ (T' ++ ere.others)) = (P', T' ++ ere.others) :=
    takeRun_run tP' fun r hr ht => by
      rcases List.mem_append.mp hr with h | h
      · rw [tT' r h] at ht; exact absurd ht (by decide)
      · exact tO r h (by rw [ht]; decide)
  have e3 : takeRun COMPRESSED_SLIM_RECEIPTS (R' ++ (P' ++ (T' ++ ere.others))) =
      (R', P' ++ (T' ++ ere.others)) :=
    takeRun_run tR' fun r hr ht => by
      simp only [List.mem_append] at hr
      rcases hr with h | h | h
      · rw [tP' r h] at ht; exact absurd ht (by decide)
      · rw [tT' r h] at ht; exact absurd ht (by decide)
      · exact tO r h (by rw [ht]; decide)
  have e2 : takeRun COMPRESSED_BODY (B' ++ (R' ++ (P' ++ (T' ++ ere.others)))) =
      (B', R' ++ (P' ++ (T' ++ ere.others))) :=
    takeRun_run tB' fun r hr ht => by
      simp only [List.mem_append] at hr
      rcases hr with h | h | h | h
      · rw [tR' r h] at ht; exact absurd ht (by decide)
      · rw [tP' r h] at ht; exact absurd ht (by decide)
      · rw [tT' r h] at ht; exact absurd ht (by decide)
      · exact tO r h (by rw [ht]; decide)
  have e1 : takeRun COMPRESSED_HEADER (H' ++ (B' ++ (R' ++ (P' ++ (T' ++ ere.others))))) =
      (H', B' ++ (R' ++ (P' ++ (T' ++ ere.others)))) :=
    takeRun_run tH' fun r hr ht => by
      simp only [List.mem_append] at hr
      rcases hr with h | h | h | h | h
      · rw [tB' r h] at ht; exact absurd ht (by decide)
      · rw [tR' r h] at ht; exact absurd ht (by decide)
      · rw [tP' r h] at ht; exact absurd ht (by decide)
      · rw [tT' r h] at ht; exact absurd ht (by decide)
      · exact tO r h (by rw [ht]; decide)
  have hothersfind : ere.others.find? (fun x => ERE_TYPES.contains x.type) = none :=
    List.find?_eq_none.mpr fun o ho => by simpa using tO o ho
  -- The offsets that the reader finds are those of the runs of the writer.
  have hoffsEq : ereOffsets ere ⟨H', B', R', P', T'⟩ = offs := by
    unfold ereOffsets ereFrontRecords EreRuns.components
    dsimp only
    rw [hAg, hFg, hcomp', hoffs', hrun]
  refine ⟨⟨H', B', R', P', T'⟩, ?_, ?_⟩
  · rw [← hHg, ← hBg, ← hRg, ← hTg]
    unfold ereRuns
    simp [hPr, bind, Except.bind, pure, Except.pure]
  rw [hoffsEq]
  unfold decodeEre
  rw [hfile]
  simp only [Except.mapError, bind, Except.bind, hsplit, hidxty, ite_true, hsp, hres, e1, e2, e3,
    e4, e5, hothersfind]
  have hdata : idxRec.data = idxData := by rw [hidxRec]
  have hrbW := readEreBlocks_write (start := ere.startingNumber) hrb hur' htu' hpu' hHg.symm
    hBg.symm hRg.symm hTg.symm hPr
  simp only [hH'l, hB'l, hdata, hread, checkPart_of hR'l, checkPart_of hT'l, checkPart_of hP'l,
    hcomp', hnpos, hnmax, ite_true, hsn, hrbW, hcm]
  generalize hmis : List.findSome? _ (List.range ere.blocks.length) = mis
  have hmis' : mis = none := by
    rw [← hmis, List.findSome?_eq_none_iff]
    intro i hi
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro k hk
    simp only [decide_eq_true_eq, Decidable.not_not]
    have hkc : k < ere.components.length := by simpa using hk
    have hi' : i < ere.blocks.length := List.mem_range.mp hi
    have hc : ere.components.toArray.getD k 0 = ere.components[k] := by
      simp [Array.getD_eq_getD_getElem?, hkc]
    rw [hc]
    have hfc : (if ere.components[k] = COMPRESSED_HEADER then 1
        else if ere.components[k] = COMPRESSED_BODY then 1 + ere.blocks.length
        else if ere.components[k] = COMPRESSED_SLIM_RECEIPTS then 1 + 2 * ere.blocks.length
        else if ere.components[k] = PROOF then 1 + 2 * ere.blocks.length + R'.length
        else 1 + 2 * ere.blocks.length + R'.length + P'.length) = first ere.components[k] := by
      rw [hfirst]
    rw [hfc]
    obtain ⟨hcl, hcf, hcr⟩ := hcase _ (List.getElem_mem hkc)
    obtain ⟨row, hrow, -, hrk⟩ := hrw i hi'
    obtain ⟨st, hst⟩ : ∃ st, (E2store.recordStarts 0 front)[first ere.components[k] + i]? =
        some st := by
      exact ⟨_, List.getElem?_eq_getElem (by rw [E2store.length_recordStarts]; omega)⟩
    have hrst := hrk k hkc
    rw [hcr i hi', hst] at hrst
    have hjr : first ere.components[k] + i < (E2store.recordStarts 0 front).length :=
      (List.getElem?_eq_some_iff.mp hst).1
    have e1 : (E2store.recordStarts 0 (front ++ [idxRec])).toArray.getD
        (first ere.components[k] + i) 0 = st := by
      rw [E2store.recordStarts_append]
      simp [List.getElem?_append_left hjr, Array.getD_eq_getD_getElem?, hst]
    have e3 : ((Array.map List.toArray offs.toArray).getD i #[]).getD k 0 =
        (offs.getD i []).getD k 0 := by
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    have e4 : (offs.getD i []).getD k 0 =
        (st : Int) - (E2store.encodedSize front : Nat) := by
      simp [List.getD_eq_getElem?_getD, hrow, hrst]
    have hstartIdx : out.size - 8 - idxData.size =
        E2store.encodedSize front := by omega
    rw [e1, e3, e4, hstartIdx]
    omega
  subst hmis'
  -- The file holds total difficulties exactly when the reader asks for them.
  have htd : checkTotalDifficulties (!T'.isEmpty)
      (preMergeHistory ere.startingNumber ere.blocks) = .ok () := by
    rw [hTe, Bool.not_not]
    cases hp : preMergeHistory ere.startingNumber ere.blocks with
    | none => rfl
    | some p =>
      have := decodeEre_totalDifficulty_iff decoded hp (List.getElem_mem hnpos)
      rw [(hflags _ (List.getElem_mem hnpos)).2.1] at this
      subst this
      cases t0 <;> rfl
  simp only [hol', ite_true, htd]
  cases hac : ere.accumulator with
  | none =>
    have hA' : A' = [] := by rw [← hAg, hac]; rfl
    rw [hA']
    simp [Option.mapM, pure, Except.pure]
  | some root =>
    have hA' : A' = [⟨ACCUMULATOR, ⟨root.toArray⟩⟩] := by rw [← hAg, hac]; rfl
    obtain ⟨hall, hroot⟩ := decodeEre_accumulator decoded hac
    have hTe' : T'.isEmpty = false := by
      rw [hTe, ← (hflags _ (List.getElem_mem hnpos)).2.1, hall _ (List.getElem_mem hnpos)]
      rfl
    rw [hA']
    simp [Option.mapM, pure, Except.pure, hTe', ereBytes32Of, hroot, Functor.map, Except.map]

/-- Contents that the reader read, written again, read back with the offsets of the writer. -/
theorem decodeEre_encodeEre {bytes out : ByteArray} {ere : Ere} {runs : EreRuns}
    -- The reader read the contents from the bytes.
    (decoded : decodeEre bytes = .ok ere)
    -- The writer writes them as `out`.
    (written : encodeEre ere = .ok out)
    -- The writer makes the runs of records `runs` of the blocks.
    (records : ereRuns ere.blocks = .ok runs)
    -- The written file has fewer than `2^63` bytes, so each offset fits in 8 signed bytes.
    (fits : out.size < 2 ^ 63) :
    -- The written bytes read back with the same contents and the offsets of those runs.
    decodeEre out = .ok { ere with offsets := ereOffsets ere runs } := by
  obtain ⟨runs', hruns, hread⟩ := decodeEre_encodeEre_runs decoded written fits
  rw [records] at hruns
  cases hruns
  exact hread

/-- The Proof records of blocks do not depend on the difficulty of each block. -/
private theorem ereProofRecords_difficulty (d i : Nat) (blocks : List EreBlock) :
    ereProofRecords i (blocks.map fun block => { block with difficulty := d }) =
      ereProofRecords i blocks := by
  induction blocks generalizing i with
  | nil => rfl
  | cons block rest ih => simp only [List.map_cons, ereProofRecords, ih]

/-- The ere writer reads neither the list of the parts nor the difficulty of each block. -/
theorem encodeEre_components_difficulty (ere : Ere) (components : List UInt16) (d : Nat) :
    encodeEre { ere with components, blocks := ere.blocks.map fun block =>
      { block with difficulty := d } } = encodeEre ere := by
  simp only [encodeEre, ereRuns, ereProofRecords_difficulty, ereFrontRecords, ereOffsets,
    List.map_map, List.filterMap_map, List.length_map, Function.comp_def]

end EthLib.Execution.History
