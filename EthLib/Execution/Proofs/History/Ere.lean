module

public import EthLib.Execution.History.Ere
public import EthLib.Execution.Proofs.History.Era1
import EthLib.Base.Proofs.CodeInjective
import EthLib.Serialization.Proofs.Ssz.Codec.CanonicalTable

/-!
# Proofs: the parts of the blocks of an ere file, and their chain

The index of an accepted file finds each part of each block, and names the part by its type.

The types of the parts follow from the parts that the file holds, and not from their count alone.

The blocks of an accepted file form a chain, as those of an era1 file do.

Before the Merge, each total difficulty adds the difficulty of its block; after it, the total stays.

The accumulator, if any, is the root of the blocks before the Merge.
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Serialization

/-- Two errors with one code come from one constructor. -/
theorem EreError.code_injective (e₁ e₂ : EreError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EreError.code

/-! ### The types of the parts -/

/-- A file holds 2 to 5 parts per block. -/
theorem componentTypes_length (receipts totalDifficulty proof : Bool) :
    2 ≤ (componentTypes receipts totalDifficulty proof).length ∧
      (componentTypes receipts totalDifficulty proof).length ≤ 5 := by
  cases receipts <;> cases totalDifficulty <;> cases proof <;> decide

/-- The types of the parts tell which parts a file holds. -/
theorem componentTypes_injective {r t p r' t' p' : Bool}
    (h : componentTypes r t p = componentTypes r' t' p') : r = r' ∧ t = t' ∧ p = p' := by
  cases r <;> cases t <;> cases p <;> cases r' <;> cases t' <;> cases p' <;>
    simp_all [componentTypes, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_SLIM_RECEIPTS,
      TOTAL_DIFFICULTY, PROOF]

/-- The count of parts does not tell which parts a file holds.

With 4 parts, the fourth is a total difficulty in one file and a proof in another. -/
theorem componentTypes_four :
    (componentTypes true true false).length = (componentTypes true false true).length ∧
      (componentTypes true true false)[3]? = some TOTAL_DIFFICULTY ∧
      (componentTypes true false true)[3]? = some PROOF := by
  decide

/-! ### The index -/

/-- An index that reads has 2 to 5 parts per block, and that many offsets for each block.

Its data is 24 bytes, plus 8 bytes per offset. -/
theorem readDynamicIndex_size {data : ByteArray} {index : DynamicIndex}
    (h : readDynamicIndex data = .ok index) :
    2 ≤ index.componentCount ∧ index.componentCount ≤ 5 ∧
      (∀ offsets ∈ index.offsets, offsets.length = index.componentCount) ∧
      data.size = 24 + 8 * (index.componentCount * index.offsets.length) := by
  unfold readDynamicIndex at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i hs
  -- The two counts stay names, so that no step reads the bytes.
  generalize Ssz.readUint data (data.size - 16) 8 = c at hc hs h
  generalize Ssz.readUint data (data.size - 8) 8 = n at hs h
  obtain rfl := Except.ok.inj h
  dsimp only
  refine ⟨by omega, by omega, fun o ho => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
    rw [List.length_map, List.length_range]
  · rw [List.length_map, List.length_range]
    exact Decidable.of_not_not hs

/-- An index that reads has its first number and count below `2^64`, and each offset in range. -/
theorem readDynamicIndex_bounds {data : ByteArray} {index : DynamicIndex}
    (h : readDynamicIndex data = .ok index) :
    index.startingNumber < 2 ^ 64 ∧ index.offsets.length < 2 ^ 64 ∧
      ∀ r ∈ index.offsets, ∀ o ∈ r, -2 ^ 63 ≤ o ∧ o < 2 ^ 63 := by
  unfold readDynamicIndex at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  have hn := E2store.readUint_eight_lt data (data.size - 8)
  have h0 := E2store.readUint_eight_lt data 0
  generalize Ssz.readUint data (data.size - 16) 8 = c at h
  generalize Ssz.readUint data (data.size - 8) 8 = n at hn h
  obtain rfl := Except.ok.inj h
  refine ⟨by simpa using h0, by rw [List.length_map, List.length_range]; simpa using hn,
    fun r hr o ho => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ho
  exact E2store.readInt64_bounds data _

/-- A decoded index records its header words, trailer words, and each 8-byte offset cell. -/
private theorem readDynamicIndex_words {data : ByteArray} {index : DynamicIndex}
    -- The byte array decodes to the index.
    (h : readDynamicIndex data = .ok index) :
    -- At least two components per block,
    2 ≤ index.componentCount ∧
      -- exact total byte length,
      data.size = 24 + 8 * (index.componentCount * index.offsets.length) ∧
      -- starting block number at offset 0,
      index.startingNumber = Ssz.readUint data 0 8 ∧
      -- component count in the penultimate 8-byte word,
      index.componentCount = Ssz.readUint data (data.size - 16) 8 ∧
      -- block count in the final 8-byte word,
      index.offsets.length = Ssz.readUint data (data.size - 8) 8 ∧
      -- and each offset cell read from its fixed 8-byte slot.
      ∀ i < index.offsets.length, ∀ k < index.componentCount,
        (index.offsets[i]?).bind (fun row => row[k]?) =
          some (E2store.readInt64 data (8 + 8 * (index.componentCount * i + k))) := by
  unfold readDynamicIndex at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i hs
  generalize Ssz.readUint data (data.size - 16) 8 = c at hc hs h ⊢
  generalize Ssz.readUint data (data.size - 8) 8 = n at hs h ⊢
  obtain rfl := Except.ok.inj h
  simp only [List.length_map, List.length_range]
  refine ⟨by omega, by omega, True.intro, True.intro, True.intro, ?_⟩
  intro i hi k hk
  simp only [List.getElem?_map, List.getElem?_range, hi, hk, Option.map_some, Option.bind_some]

/-- Reducing a signed 64-bit little-endian word modulo `2^64` recovers its unsigned value. -/
private theorem readInt64_mod_two_pow (data : ByteArray) (pos : Nat) :
    (E2store.readInt64 data pos % 2 ^ 64).toNat = Ssz.readUint data pos 8 := by
  have fits := Ssz.readUint_lt data pos 8
  unfold E2store.readInt64
  rw [BitVec.toInt_emod_two_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Int.toNat_natCast]

/-- Two byte arrays of equal 8-byte-multiple size that agree on every 8-byte word are equal. -/
private theorem eq_of_readUint_eight {a b : ByteArray} {count : Nat}
    (sa : a.size = 8 * count) (sb : b.size = 8 * count)
    (words : ∀ i < count, Ssz.readUint a (8 * i) 8 = Ssz.readUint b (8 * i) 8) :
    a = b := by
  apply ByteArray.ext_getElem (sa.trans sb.symm)
  intro i ia ib
  let word := i / 8
  let within := i % 8
  have wordLt : word < count := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have boundsA : 8 * word + 8 ≤ a.size := by omega
  have boundsB : 8 * word + 8 ≤ b.size := by omega
  have eq : a.extract (8 * word) (8 * word + 8) = b.extract (8 * word) (8 * word + 8) := by
    rw [← Ssz.uintBytes_readUint_slice a _ _ boundsA, ← Ssz.uintBytes_readUint_slice b _ _ boundsB,
      words word wordLt]
  have subA : within < (a.extract (8 * word) (8 * word + 8)).size := by
    rw [ByteArray.size_extract, Nat.min_eq_left boundsA]
    have lt := Nat.mod_lt i (by decide : 0 < 8)
    omega
  have subB : within < (b.extract (8 * word) (8 * word + 8)).size := eq ▸ subA
  have value : (a.extract (8 * word) (8 * word + 8))[within]'subA =
      (b.extract (8 * word) (8 * word + 8))[within]'subB := by
    congr
  rw [ByteArray.getElem_extract, ByteArray.getElem_extract] at value
  simpa [word, within, Nat.div_add_mod] using value

/-- Two byte arrays that decode to the same dynamic index are identical. -/
theorem readDynamicIndex_inj {data other : ByteArray} {index : DynamicIndex}
    -- The first byte array decodes to the index.
    (first : readDynamicIndex data = .ok index)
    -- The second byte array decodes to the same index.
    (second : readDynamicIndex other = .ok index) :
    -- Both byte arrays are equal.
    data = other := by
  obtain ⟨positive, size, start, components, count, cell⟩ := readDynamicIndex_words first
  obtain ⟨_, size', start', components', count', cell'⟩ := readDynamicIndex_words second
  let body := index.componentCount * index.offsets.length
  have sizeEq : data.size = other.size := size.trans size'.symm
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
  · let q := w - 1
    have rowLt : q / index.componentCount < index.offsets.length :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; omega)
    have colLt : q % index.componentCount < index.componentCount := Nat.mod_lt _ (by omega)
    have off : 8 + 8 * (index.componentCount * (q / index.componentCount) +
        q % index.componentCount) = 8 * w := by
      rw [Nat.div_add_mod]; omega
    have sameCell := Option.some.inj ((cell _ rowLt _ colLt).symm.trans (cell' _ rowLt _ colLt))
    rw [off] at sameCell
    rw [← readInt64_mod_two_pow data, ← readInt64_mod_two_pow other, sameCell]

/-! ### The records and the blocks -/

/-- A run and the records after it are the records. -/
private theorem takeRun_append (type : UInt16) (rs : List E2store.Record) :
    (takeRun type rs).1 ++ (takeRun type rs).2 = rs :=
  List.takeWhile_append_dropWhile

/-- Each record of a run has the type of the run. -/
private theorem takeRun_type {type : UInt16} {rs : List E2store.Record} {r : E2store.Record}
    (h : r ∈ (takeRun type rs).1) : r.type = type := by
  unfold takeRun at h
  induction rs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · simpa using ‹(r.type == type) = true›
      · exact ih h
    · simp at h

/-- A run of records, then records of other types, is that run and those records. -/
theorem takeRun_run {type : UInt16} {run rest : List E2store.Record}
    (hrun : ∀ r ∈ run, r.type = type) (hrest : ∀ r ∈ rest, r.type ≠ type) :
    takeRun type (run ++ rest) = (run, rest) := by
  induction run with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rs => simp [takeRun, hrest r (by simp)]
  | cons r rs ih =>
    have ih' := ih fun x hx => hrun x (by simp [hx])
    have hr := hrun r (by simp)
    simp only [takeRun, List.cons_append, List.takeWhile_cons, List.dropWhile_cons, hr,
      beq_self_eq_true, ↓reduceIte] at ih' ⊢
    obtain ⟨h1, h2⟩ := Prod.mk.inj ih'
    rw [h1, h2]

/-- A part with a record per block, or none, has an entry per block. -/
theorem partOf_length {run : List E2store.Record} {count : Nat}
    (h : run = [] ∨ run.length = count) : (partOf run count).length = count := by
  unfold partOf
  rcases h with rfl | h
  · simp
  · split <;> simp_all

/-- Each entry of a part is a record exactly when the file holds that part. -/
theorem partOf_isSome {run : List E2store.Record} {count i : Nat}
    (hi : i < (partOf run count).length) : ((partOf run count)[i]).isSome = !run.isEmpty := by
  unfold partOf at hi ⊢
  split <;> simp_all

/-- A part read from an optional record is there exactly when the record is. -/
private theorem option_mapM_isSome {α β : Type} {f : α → Except EreError β} {o : Option α}
    {v : Option β} (h : o.mapM f = .ok v) : v.isSome = o.isSome := by
  cases o with
  | none =>
    simp only [Option.mapM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | some a =>
    cases hf : f a <;> simp [Option.mapM, hf, Functor.map, Except.map] at h
    subst h
    rfl

/-- A block read alone has the parts of its records, the header decompressed from its record. -/
theorem readEreBlock_spec {start i : Nat} {records : BlockRecords}
    -- These are the block and the parent hash that the records read to.
    {block : EreBlock} {parent : Base.Hash32}
    -- The records read as a block, with the parent hash in its header.
    (h : readEreBlock start i records = .ok (block, parent)) :
    -- The header record decompresses to the header.
    Networking.Snappy.decodeFrames records.1.data = .ok block.header ∧
      -- The block has receipts exactly when there is a receipts record.
      block.receipts.isSome = records.2.2.1.isSome ∧
      -- The block has a total difficulty exactly when there is a record of it.
      block.totalDifficulty.isSome = records.2.2.2.1.isSome ∧
      -- The block has a proof exactly when there is a proof record.
      block.proof.isSome = records.2.2.2.2.isSome ∧
      -- The header decodes to one RLP item.
      ∃ item, Rlp.decode block.header = .ok item ∧
        -- Its number is the first number plus `i`.
        Execution.Network.headerNumber item = .ok (start + i) ∧
        -- Its difficulty is the difficulty of the block.
        Execution.Network.headerDifficulty item = .ok block.difficulty ∧
        -- Its parent hash is the one read.
        Execution.Network.headerParent item = .ok parent := by
  obtain ⟨hr, b, r, t, p⟩ := records
  unfold readEreBlock decompressPart ereRlpItem at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (first | (split at h <;> try cases h))
  all_goals
    have := option_mapM_isSome ‹Option.mapM _ r = Except.ok _›
    have := option_mapM_isSome ‹Option.mapM _ t = Except.ok _›
    have := option_mapM_isSome ‹Option.mapM _ p = Except.ok _›
    simp_all [Base.mapError_ok_iff]

/-- A part read from a record that is there is there, and is what the record reads to. -/
private theorem option_mapM_some {α β : Type} {f : α → Except EreError β} {o : Option α}
    {v : Option β} (h : o.mapM f = .ok v) {a : α} (ha : o = some a) :
    ∃ b, v = some b ∧ f a = .ok b := by
  subst ha
  cases hf : f a with
  | error e => simp [Option.mapM, hf, Functor.map, Except.map] at h
  | ok b =>
    simp only [Option.mapM, hf, Functor.map, Except.map, Except.ok.injEq] at h
    exact ⟨b, h.symm, rfl⟩

/-- A block read alone has the parts that its records read to. -/
theorem readEreBlock_parts {start i : Nat} {records : BlockRecords}
    -- These are the block and the parent hash that the records read to.
    {block : EreBlock} {parent : Base.Hash32}
    -- The records read as a block, with the parent hash in its header.
    (h : readEreBlock start i records = .ok (block, parent)) :
    -- The body record decompresses to the body.
    Networking.Snappy.decodeFrames records.2.1.data = .ok block.body ∧
      -- A receipts record decompresses to the receipts of the block.
      (∀ rr, records.2.2.1 = some rr → ∃ rc, block.receipts = some rc ∧
        Networking.Snappy.decodeFrames rr.data = .ok rc) ∧
      -- A record of the total difficulty holds it on 32 bytes, little-endian.
      (∀ tt, records.2.2.2.1 = some tt → ∃ td, ereBytes32Of tt = .ok td ∧
        block.totalDifficulty = some (BitVec.ofNat 256 (Base.ByteOrder.ofLE td))) ∧
      -- A proof record gives the proof of the block.
      (∀ pp, records.2.2.2.2 = some pp → ∃ proof, block.proof = some proof ∧
        -- For block number 0, the proof is the data of its record, unread.
        (start + i = 0 → proof = .genesis pp.data) ∧
        -- For any other block, the proof is read from its record.
        (start + i ≠ 0 → readProof i pp = .ok proof)) := by
  obtain ⟨hr, b, r, t, p⟩ := records
  unfold readEreBlock decompressPart ereRlpItem at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (first | (split at h <;> try cases h))
  all_goals
    have hR := fun (a : E2store.Record) (ha : r = some a) =>
      option_mapM_some ‹Option.mapM _ r = Except.ok _› ha
    have hT := fun (a : E2store.Record) (ha : t = some a) =>
      option_mapM_some ‹Option.mapM _ t = Except.ok _› ha
    have hP := fun (a : E2store.Record) (ha : p = some a) =>
      option_mapM_some ‹Option.mapM _ p = Except.ok _› ha
    refine ⟨by simp_all [Base.mapError_ok_iff], fun rr e => ?_, fun tt e => ?_, fun pp e => ?_⟩
    · obtain ⟨rc, h1, h2⟩ := hR rr e
      exact ⟨rc, h1, Base.mapError_ok_iff.mp h2⟩
    · obtain ⟨x, h1, h2⟩ := hT tt e
      rcases hb : ereBytes32Of tt with e' | td
      · simp [hb] at h2
      · simp only [hb, Except.ok.injEq] at h2
        exact ⟨td, rfl, h1.trans (congrArg some h2.symm)⟩
    · obtain ⟨x, h1, h2⟩ := hP pp e
      refine ⟨x, h1, fun hz => ?_, fun hz => ?_⟩
      · rw [ite_eq_left hz] at h2
        exact (Except.ok.inj h2).symm
      · rwa [ite_eq_right hz] at h2

/-- Reading blocks reads the first block, checks it against the block before, then reads on. -/
theorem readEreBlocks_link {start i : Nat} {before : Option (Base.Hash32 × Option Nat)}
    -- These are the first records, the records after them, and the blocks.
    {r : BlockRecords} {rest : List BlockRecords} {blocks : List EreBlock}
    -- The blocks read from the first records and the rest after them.
    (h : readEreBlocks start i before (r :: rest) = .ok blocks) :
    -- The first records read as block `i`, with the parent hash in its header.
    ∃ block parent bs, readEreBlock start i r = .ok (block, parent) ∧
      -- The parent hash is the hash of the block before.
      (∀ hash tdBefore, before = some (hash, tdBefore) → parent = hash ∧
        -- Where both have one, the total difficulty adds this difficulty to the one before.
        ∀ tb v, tdBefore = some tb → block.totalDifficulty = some v →
          v.toNat = tb + block.difficulty) ∧
      -- With no block before and a file from 0, its total difficulty, if any, is its difficulty.
      (before = none → start = 0 →
        ∀ v, block.totalDifficulty = some v → v.toNat = block.difficulty) ∧
      -- The rest read as the blocks after it, with its hash and total difficulty before them.
      readEreBlocks start (i + 1) (some (Cryptography.Hash.Keccak.keccak256 block.header,
        block.totalDifficulty.map (·.toNat))) rest = .ok bs ∧
      -- The blocks are that block, then those.
      blocks = block :: bs := by
  rw [readEreBlocks] at h
  rcases hr : readEreBlock start i r with e | ⟨block, parent⟩
  · simp [hr, bind, Except.bind] at h
  simp only [hr, bind, Except.bind] at h
  rcases hb : readEreBlocks start (i + 1) (some (Cryptography.Hash.Keccak.keccak256 block.header,
      block.totalDifficulty.map (·.toNat))) rest with e | bs
  · rcases before with _ | ⟨hash, tdBefore⟩ <;> simp [hb] at h <;>
      repeat' split at h <;> simp_all
  · refine ⟨block, parent, bs, rfl, ?_, ?_, hb, ?_⟩ <;>
      rcases before with _ | ⟨hash, tdBefore⟩ <;> simp [hb] at h <;>
      repeat' split at h <;> simp_all [pure, Except.pure]
    all_goals
      intros
      subst_vars
      grind

/-- Reading blocks gives one block per tuple, whose header decompresses from its record. -/
theorem readEreBlocks_spec {start i : Nat} {before : Option (Base.Hash32 × Option Nat)}
    -- These are the tuples of records, one per block, and the blocks.
    {ts : List BlockRecords} {blocks : List EreBlock}
    -- The tuples of records read as the blocks.
    (h : readEreBlocks start i before ts = .ok blocks) :
    -- There is one block per tuple.
    blocks.length = ts.length ∧ ∀ k (hk : k < blocks.length) (hk' : k < ts.length),
      -- The header record of each tuple decompresses to the header of its block.
      Networking.Snappy.decodeFrames (ts[k]).1.data = .ok blocks[k].header ∧
        -- The block has receipts exactly when its tuple has a receipts record.
        blocks[k].receipts.isSome = (ts[k]).2.2.1.isSome ∧
        -- The block has a total difficulty exactly when its tuple has a record of it.
        blocks[k].totalDifficulty.isSome = (ts[k]).2.2.2.1.isSome ∧
        -- The block has a proof exactly when its tuple has a proof record.
        blocks[k].proof.isSome = (ts[k]).2.2.2.2.isSome := by
  induction ts generalizing i before blocks with
  | nil =>
    rw [readEreBlocks] at h
    cases h
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons r rest ih =>
    obtain ⟨block, _, bs, hr, -, -, hbs, rfl⟩ := readEreBlocks_link h
    obtain ⟨hl, hk⟩ := ih hbs
    refine ⟨by simp [hl], fun k hk1 hk2 => ?_⟩
    cases k with
    | zero =>
      obtain ⟨h1, h2, h3, h4, -⟩ := readEreBlock_spec hr
      exact ⟨h1, h2, h3, h4⟩
    | succ k => exact hk k (by simpa using hk1) (by simpa using hk2)

/-- Reading blocks reads each block alone, at its place. -/
theorem readEreBlocks_each {start i : Nat} {before : Option (Base.Hash32 × Option Nat)}
    {ts : List BlockRecords} {blocks : List EreBlock}
    (h : readEreBlocks start i before ts = .ok blocks) :
    ∀ k (hk : k < blocks.length) (hk' : k < ts.length),
      ∃ parent, readEreBlock start (i + k) ts[k] = .ok (blocks[k], parent) := by
  induction ts generalizing i before blocks with
  | nil => exact fun k _ hk' => absurd hk' (Nat.not_lt_zero _)
  | cons r rest ih =>
    obtain ⟨block, parent, bs, hr, -, -, hbs, rfl⟩ := readEreBlocks_link h
    intro k hk hk'
    cases k with
    | zero => exact ⟨parent, hr⟩
    | succ k =>
      obtain ⟨p, hp⟩ := ih hbs k (by simpa using hk) (by simpa using hk')
      exact ⟨p, by rw [show i + (k + 1) = i + 1 + k by omega]; exact hp⟩

/-- Blocks that pass the check of the Merge have zero difficulty after a block of zero difficulty.

If a block before them had zero difficulty, they all have zero difficulty. -/
private theorem checkMerge_spec : ∀ {i : Nat} {merged : Bool} {bs : List EreBlock},
    checkMerge i merged bs = .ok () →
      (merged = true → ∀ k (hk : k < bs.length), bs[k].difficulty = 0) ∧
      ∀ j k (hjk : j < k) (hk : k < bs.length), bs[j].difficulty = 0 → bs[k].difficulty = 0
  | _, _, [], _ => ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _),
      fun _ k _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | i, merged, b :: rest, h => by
    rw [checkMerge] at h
    split at h
    · cases h
    rename_i hc
    obtain ⟨ih1, ih2⟩ := checkMerge_spec h
    refine ⟨fun hm k hk => ?_, fun j k hjk hk hj => ?_⟩
    · cases k with
      | zero => simp only [hm, true_and, Decidable.not_not] at hc; exact hc
      | succ k => exact ih1 (by simp [hm]) k (by simpa using hk)
    · cases k with
      | zero => omega
      | succ k =>
        cases j with
        | zero =>
          exact ih1 (by simp only [List.getElem_cons_zero] at hj; simp [hj]) k
            (by simpa using hk)
        | succ j => exact ih2 j k (by omega) (by simpa using hk) hj

/-- Read blocks form a chain from the block before them. -/
private theorem readEreBlocks_chain {start i : Nat} {before : Option (Base.Hash32 × Option Nat)}
    -- These are the tuples of records, one per block, and the blocks.
    {ts : List BlockRecords} {blocks : List EreBlock}
    -- The tuples of records read as the blocks, from the block `i` on.
    (h : readEreBlocks start i before ts = .ok blocks)
    -- The place `k` is the place of one of the blocks.
    {k : Nat} (hk : k < blocks.length) :
    -- The header of the block at `k` decodes to one RLP item.
    ∃ item, Rlp.decode blocks[k].header = .ok item ∧
      -- Its number is the first number plus `i + k`.
      Execution.Network.headerNumber item = .ok (start + (i + k)) ∧
      -- Its difficulty is the difficulty of the block.
      Execution.Network.headerDifficulty item = .ok blocks[k].difficulty ∧
      -- The first block links to the block before, or starts the chain.
      (k = 0 →
        -- When there is a block before, the first block names its hash as its parent.
        (∀ hash tdBefore, before = some (hash, tdBefore) →
          Execution.Network.headerParent item = .ok hash ∧
            -- Where both are known, its total difficulty is the one before plus its difficulty.
            ∀ tb v, tdBefore = some tb → blocks[k].totalDifficulty = some v →
              v.toNat = tb + blocks[k].difficulty) ∧
        -- With no block before and a file from 0, its total difficulty, if any, is its difficulty.
        (before = none → start = 0 →
          ∀ v, blocks[k].totalDifficulty = some v → v.toNat = blocks[k].difficulty)) ∧
      -- Each later block names the Keccak-256 hash of the header before as its parent.
      ∀ j (hj : k = j + 1),
        Execution.Network.headerParent item =
            .ok (Cryptography.Hash.Keccak.keccak256 (blocks[j]'(by omega)).header) ∧
          -- Where both are known, its total difficulty is the one before plus its difficulty.
          ∀ tb v, (blocks[j]'(by omega)).totalDifficulty = some tb →
            blocks[k].totalDifficulty = some v → v.toNat = tb.toNat + blocks[k].difficulty := by
  induction ts generalizing i before blocks k with
  | nil =>
    rw [readEreBlocks] at h
    cases h
    exact absurd hk (Nat.not_lt_zero _)
  | cons r rest ih =>
    obtain ⟨block, parent, bs, hr, hs, hn, hbs, rfl⟩ := readEreBlocks_link h
    cases k with
    | zero =>
      obtain ⟨-, -, -, -, item, hi, hnum, hd, hp⟩ := readEreBlock_spec hr
      refine ⟨item, hi, by simpa using hnum, hd, fun _ => ⟨fun hash tdBefore hb => ?_, hn⟩,
        fun j hj => absurd hj (by omega)⟩
      obtain ⟨rfl, htd⟩ := hs hash tdBefore hb
      exact ⟨hp, htd⟩
    | succ k =>
      obtain ⟨item, hi, hnum, hd, h0, hj⟩ := ih hbs (k := k) (by simpa using hk)
      refine ⟨item, hi, ?_, hd, fun h => absurd h (by omega), fun j hj' => ?_⟩
      · rw [hnum]
        congr 2
        omega
      cases j with
      | zero =>
        refine ⟨((h0 (by omega)).1 _ _ rfl).1, fun tb v htb hv => ?_⟩
        have htb' : block.totalDifficulty.map (·.toNat) = some tb.toNat := by
          rw [show block.totalDifficulty = some tb from htb]
          rfl
        exact ((h0 (by omega)).1 _ _ rfl).2 tb.toNat v htb' hv
      | succ j => exact hj j (by omega)

/-- A file that passes the check of its total difficulties holds them exactly with history. -/
private theorem checkTotalDifficulties_spec {held : Bool} {preMerge : Option Bool}
    (h : checkTotalDifficulties held preMerge = .ok ()) (p : Bool) (hp : preMerge = some p) :
    held = p := by
  subst hp
  cases held <;> cases p <;> simp_all [checkTotalDifficulties]

/-- Blocks that pass the check of the Merge and may hold history before it start before it. -/
private theorem difficulty_ne_zero_of_preMergeHistory {start : Nat} {blocks : List EreBlock}
    {first : EreBlock} (hcm : checkMerge 0 false blocks = .ok ())
    (hp : preMergeHistory start blocks ≠ some false) (hf : blocks.head? = some first) :
    first.difficulty ≠ 0 := by
  intro h0
  obtain ⟨-, hmono⟩ := checkMerge_spec hcm
  cases blocks with
  | nil => simp at hf
  | cons b rest =>
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst hf
    apply hp
    unfold preMergeHistory
    by_cases hs : start = 0
    · cases rest with
      | nil => simp [hs, h0]
      | cons c rest' =>
        have hc := hmono 0 1 (by omega) (by simp) (by simpa using h0)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc
        simp [hs, hc]
    · simp [hs, h0]

/-- A part that passes its check has a record per block, or none. -/
private theorem checkPart_ok {type : UInt16} {run : List E2store.Record} {count : Nat} {u : Unit}
    (h : checkPart type run count = .ok u) : run = [] ∨ run.length = count := by
  unfold checkPart at h
  split at h
  · rename_i hc
    simpa using hc
  · cases h

/-- The tuples of the blocks: one per header, with the parts that the file holds. -/
private theorem parts_spec {headers bodies receipts tds proofs : List E2store.Record}
    -- The tuples zip the headers, bodies and optional receipts, total difficulties and proofs.
    {parts : List BlockRecords} (hparts : parts = headers.zip (bodies.zip
      ((partOf receipts headers.length).zip ((partOf tds headers.length).zip
        (partOf proofs headers.length)))))
    -- There is one body per header.
    (hb : bodies.length = headers.length)
    -- There are no receipts records, or one per header.
    (hr : receipts = [] ∨ receipts.length = headers.length)
    -- There are no total difficulty records, or one per header.
    (ht : tds = [] ∨ tds.length = headers.length)
    -- There are no proof records, or one per header.
    (hp : proofs = [] ∨ proofs.length = headers.length) :
    -- There is one tuple per header.
    parts.length = headers.length ∧ ∀ k (hk : k < parts.length),
      -- The tuple at `k` holds the header at `k`.
      ∃ hk' : k < headers.length, (parts[k]).1 = headers[k] ∧
        -- It has a receipts record exactly when the file holds receipts.
        (parts[k]).2.2.1.isSome = !receipts.isEmpty ∧
        -- It has a total difficulty record exactly when the file holds total difficulties.
        (parts[k]).2.2.2.1.isSome = !tds.isEmpty ∧
        -- It has a proof record exactly when the file holds proofs.
        (parts[k]).2.2.2.2.isSome = !proofs.isEmpty := by
  subst hparts
  have lr := partOf_length hr
  have lt := partOf_length ht
  have lp := partOf_length hp
  refine ⟨by simp [lr, lt, lp, hb], fun k hk => ?_⟩
  have hk' : k < headers.length := by simp [lr, lt, lp, hb] at hk; exact hk
  refine ⟨hk', ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [List.getElem_zip]
    exact partOf_isSome (by rw [lr]; exact hk')
  · simp only [List.getElem_zip]
    exact partOf_isSome (by rw [lt]; exact hk')
  · simp only [List.getElem_zip]
    exact partOf_isSome (by rw [lp]; exact hk')

/-- An entry of a part that the file holds is the record of its block. -/
private theorem partOf_getElem {run : List E2store.Record} {count i : Nat}
    (h : i < run.length) (hi : i < (partOf run count).length) :
    (partOf run count)[i] = some run[i] := by
  unfold partOf at hi ⊢
  split
  · rename_i he
    simp [List.isEmpty_iff.mp he] at h
  · simp

/-- The tuple of each block holds the records of its body and of the parts that the file holds. -/
private theorem parts_records {headers bodies receipts tds proofs : List E2store.Record}
    -- The tuples zip the headers, bodies and optional receipts, total difficulties and proofs.
    {parts : List BlockRecords} (hparts : parts = headers.zip (bodies.zip
      ((partOf receipts headers.length).zip ((partOf tds headers.length).zip
        (partOf proofs headers.length)))))
    -- The place `k` is the place of one of the tuples.
    {k : Nat} (hk : k < parts.length)
    -- There is a body at `k`.
    (hb : k < bodies.length) :
    -- The tuple at `k` holds the body at `k`.
    (parts[k]).2.1 = bodies[k] ∧
      -- If there is a receipts record at `k`, the tuple holds it.
      (∀ h : k < receipts.length, (parts[k]).2.2.1 = some receipts[k]) ∧
      -- If there is a total difficulty record at `k`, the tuple holds it.
      (∀ h : k < tds.length, (parts[k]).2.2.2.1 = some tds[k]) ∧
      -- If there is a proof record at `k`, the tuple holds it.
      (∀ h : k < proofs.length, (parts[k]).2.2.2.2 = some proofs[k]) := by
  subst hparts
  simp only [List.getElem_zip]
  exact ⟨trivial, fun h => partOf_getElem h _, fun h => partOf_getElem h _,
    fun h => partOf_getElem h _⟩

/-- Each type of a part is the header, the body, or a part that the file holds. -/
theorem mem_componentTypes {r t p : Bool} {ty : UInt16}
    (h : ty ∈ componentTypes r t p) :
    ty = COMPRESSED_HEADER ∨ ty = COMPRESSED_BODY ∨ (ty = COMPRESSED_SLIM_RECEIPTS ∧ r) ∨
      (ty = TOTAL_DIFFICULTY ∧ t) ∨ (ty = PROOF ∧ p) := by
  cases r <;> cases t <;> cases p <;> simp [componentTypes] at h <;> simp [h]

/-- The first part of each block is its header. -/
private theorem componentTypes_zero (r t p : Bool) (h : 0 < (componentTypes r t p).length) :
    (componentTypes r t p)[0] = COMPRESSED_HEADER := by
  cases r <;> cases t <;> cases p <;> rfl

/-- In the records of a file, the decoder finds each part of each block at a record of its type. -/
private theorem record_of_part {records : List E2store.Record} {version : E2store.Record}
    -- These are the five runs, the rest, the places `i` and `j`, and the record type `ty`.
    {H B R P T rest : List E2store.Record} {i j : Nat} {ty : UInt16}
    -- The records are the Version record, then the five runs in that order, then the rest.
    (hrec : records = version :: (H ++ (B ++ (R ++ (P ++ (T ++ rest))))))
    -- The block `i` is one of the blocks, one per header.
    (hi : i < H.length)
    -- There is one body per header.
    (hb : B.length = H.length)
    -- There are no receipts records, or one per header.
    (hr : R = [] ∨ R.length = H.length)
    -- There are no proof records, or one per header.
    (hp : P = [] ∨ P.length = H.length)
    -- There are no total difficulty records, or one per header.
    (ht : T = [] ∨ T.length = H.length)
    -- Each header record has the header type.
    (tH : ∀ r ∈ H, r.type = COMPRESSED_HEADER)
    -- Each body record has the body type.
    (tB : ∀ r ∈ B, r.type = COMPRESSED_BODY)
    -- Each receipts record has the receipts type.
    (tR : ∀ r ∈ R, r.type = COMPRESSED_SLIM_RECEIPTS)
    -- Each proof record has the proof type.
    (tP : ∀ r ∈ P, r.type = PROOF)
    -- Each total difficulty record has the total difficulty type.
    (tT : ∀ r ∈ T, r.type = TOTAL_DIFFICULTY)
    -- The type `ty` is one of the types of the parts that the file holds.
    (hty : ty ∈ componentTypes (!R.isEmpty) (!T.isEmpty) (!P.isEmpty))
    -- The place `j` is the place of the first record of the run of type `ty`, plus `i`.
    (hj : j = (if ty = COMPRESSED_HEADER then 1
        else if ty = COMPRESSED_BODY then 1 + H.length
        else if ty = COMPRESSED_SLIM_RECEIPTS then 1 + 2 * H.length
        else if ty = PROOF then 1 + 2 * H.length + R.length
        else 1 + 2 * H.length + R.length + P.length) + i) :
    -- There is a record at `j`, and it has the type `ty`.
    ∃ hj' : j < records.length, records[j].type = ty ∧
      -- The header part is the header record of the block.
      (ty = COMPRESSED_HEADER → records[j] = H[i]) ∧
      -- The body part is the body record of the block.
      (ty = COMPRESSED_BODY → B[i]? = some records[j]) ∧
      -- The receipts part is the receipts record of the block.
      (ty = COMPRESSED_SLIM_RECEIPTS → R[i]? = some records[j]) ∧
      -- The total difficulty part is the total difficulty record of the block.
      (ty = TOTAL_DIFFICULTY → T[i]? = some records[j]) ∧
      -- The proof part is the proof record of the block.
      (ty = PROOF → P[i]? = some records[j]) := by
  subst hrec
  -- An entry after a front list is the entry of the rest, and the record has the type of its run.
  have app (A L : List E2store.Record) (x : Nat) : (A ++ L)[A.length + x]? = L[x]? := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have nonempty {L : List E2store.Record} (h : L = [] ∨ L.length = H.length)
      (hl : (!L.isEmpty) = true) : L.length = H.length := by
    rcases h with rfl | h
    · simp at hl
    · exact h
  suffices key : ∃ x, (version :: (H ++ (B ++ (R ++ (P ++ (T ++ rest))))))[j]? = some x ∧
      x.type = ty ∧ (ty = COMPRESSED_HEADER → x = H[i]) ∧
      (ty = COMPRESSED_BODY → B[i]? = some x) ∧
      (ty = COMPRESSED_SLIM_RECEIPTS → R[i]? = some x) ∧
      (ty = TOTAL_DIFFICULTY → T[i]? = some x) ∧ (ty = PROOF → P[i]? = some x) by
    obtain ⟨x, hx, htx, hhx, hb', hr', ht', hp'⟩ := key
    obtain ⟨hj', hxe⟩ := List.getElem?_eq_some_iff.mp hx
    subst hxe
    exact ⟨hj', htx, hhx, hb', hr', ht', hp'⟩
  rcases mem_componentTypes hty with rfl | rfl | ⟨rfl, hR⟩ | ⟨rfl, hT⟩ | ⟨rfl, hP⟩
  · rw [ite_eq_left rfl] at hj
    subst hj
    refine ⟨H[i], ?_, tH _ (List.getElem_mem _), fun _ => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi]
  · rw [ite_eq_right (by decide), ite_eq_left rfl] at hj
    subst hj
    refine ⟨B[i]'(by omega), ?_, tB _ (List.getElem_mem _), fun h => absurd h (by decide),
      fun _ => List.getElem?_eq_getElem _, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rw [show 1 + H.length + i = H.length + i + 1 by omega, List.getElem?_cons_succ, app,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
  · have hl := nonempty hr hR
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at hj
    subst hj
    refine ⟨R[i]'(by omega), ?_, tR _ (List.getElem_mem _), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ => List.getElem?_eq_getElem _,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rw [show 1 + 2 * H.length + i = H.length + (B.length + i) + 1 by omega,
      List.getElem?_cons_succ, app, app, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem]
  · have hl := nonempty ht hT
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)] at hj
    subst hj
    refine ⟨T[i]'(by omega), ?_, tT _ (List.getElem_mem _), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => List.getElem?_eq_getElem _, fun h => absurd h (by decide)⟩
    rw [show 1 + 2 * H.length + R.length + P.length + i =
        H.length + (B.length + (R.length + (P.length + i))) + 1 by omega,
      List.getElem?_cons_succ, app, app, app, app, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem]
  · have hl := nonempty hp hP
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl] at hj
    subst hj
    refine ⟨P[i]'(by omega), ?_, tP _ (List.getElem_mem _), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => List.getElem?_eq_getElem _⟩
    rw [show 1 + 2 * H.length + R.length + i = H.length + (B.length + (R.length + i)) + 1 by
        omega,
      List.getElem?_cons_succ, app, app, app, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem]

/-! ### Accepted files -/

/-- What an accepted file passed on its way: its runs of records, index, blocks, accumulator. -/
private theorem decodeEre_facts {bytes : ByteArray} {ere : Ere}
    -- The bytes decode to the file `ere`.
    (h : decodeEre bytes = .ok ere) :
    -- There are records, the Version and index records, an optional accumulator, runs, an index.
    ∃ (records : List E2store.Record) (version idx : E2store.Record)
      (acc : Option E2store.Record)
      (headers bodies receipts proofs tds others : List E2store.Record) (index : DynamicIndex),
      -- The bytes decode to the records.
      E2store.decode bytes = .ok records ∧
      -- The records are the Version record, five runs, others, an optional accumulator, the index.
      records = version :: (headers ++ (bodies ++ (receipts ++ (proofs ++ (tds ++
        (others ++ (acc.toList ++ [idx]))))))) ∧
      -- Each header record has the header type.
      (∀ r ∈ headers, r.type = COMPRESSED_HEADER) ∧
      -- Each body record has the body type.
      (∀ r ∈ bodies, r.type = COMPRESSED_BODY) ∧
      -- Each receipts record has the receipts type.
      (∀ r ∈ receipts, r.type = COMPRESSED_SLIM_RECEIPTS) ∧
      -- Each proof record has the proof type.
      (∀ r ∈ proofs, r.type = PROOF) ∧
      -- Each total difficulty record has the total difficulty type.
      (∀ r ∈ tds, r.type = TOTAL_DIFFICULTY) ∧
      -- There is at least one header.
      0 < headers.length ∧
      -- There are at most 8192 headers.
      headers.length ≤ MAX_ERA1_BLOCKS ∧
      -- There is one body per header.
      bodies.length = headers.length ∧
      -- There are no receipts records, or one per header.
      (receipts = [] ∨ receipts.length = headers.length) ∧
      -- There are no proof records, or one per header.
      (proofs = [] ∨ proofs.length = headers.length) ∧
      -- There are no total difficulty records, or one per header.
      (tds = [] ∨ tds.length = headers.length) ∧
      -- The types of the parts of the file are those of the runs that are not empty.
      ere.components = componentTypes (!receipts.isEmpty) (!tds.isEmpty) (!proofs.isEmpty) ∧
      -- The data of the index record reads to the index.
      readDynamicIndex idx.data = .ok index ∧
      -- The index counts as many parts per block as the file has types of parts.
      index.componentCount = ere.components.length ∧
      -- The index has one list of offsets per header.
      index.offsets.length = headers.length ∧
      -- The first number of the index is a multiple of 8192.
      index.startingNumber % MAX_ERA1_BLOCKS = 0 ∧
      -- The file keeps the offsets of the index.
      ere.offsets = index.offsets ∧
      -- The file starts at the first number of the index.
      ere.startingNumber = index.startingNumber ∧
      -- From the start of the index record, offset `k` of block `i` is the start of its record.
      (∀ i < headers.length, ∀ k (hk : k < ere.components.length),
        ((bytes.size - 8 - idx.data.size : Nat) : Int) + (index.offsets.getD i []).getD k 0 =
          ((E2store.recordStarts 0 records).getD
            ((if ere.components[k] = COMPRESSED_HEADER then 1
              else if ere.components[k] = COMPRESSED_BODY then 1 + headers.length
              else if ere.components[k] = COMPRESSED_SLIM_RECEIPTS then 1 + 2 * headers.length
              else if ere.components[k] = PROOF then 1 + 2 * headers.length + receipts.length
              else 1 + 2 * headers.length + receipts.length + proofs.length) + i) 0 : Nat)) ∧
      -- The tuples of records of the blocks read as the blocks of the file, from its first number.
      readEreBlocks index.startingNumber 0 none (headers.zip (bodies.zip
        ((partOf receipts headers.length).zip ((partOf tds headers.length).zip
          (partOf proofs headers.length))))) = .ok ere.blocks ∧
      -- Where the blocks tell, it holds total difficulties exactly when it holds pre-Merge history.
      checkTotalDifficulties (!tds.isEmpty) (preMergeHistory ere.startingNumber ere.blocks) =
        .ok () ∧
      -- A file with an accumulator root holds total difficulties.
      (∀ root, ere.accumulator = some root → tds ≠ [] ∧
        -- That root is the root of the blocks before the Merge.
        preMergeRoot ere.blocks = .ok root) ∧
      -- No block of nonzero difficulty comes after a block of zero difficulty.
      checkMerge 0 false ere.blocks = .ok () ∧
      -- The file keeps the other records.
      ere.others = others ∧
      -- No other record has a type of the ere document.
      (∀ r ∈ others, r.type ∉ ERE_TYPES) := by
  unfold decodeEre at h
  rcases hf : E2store.decodeFile bytes with e | records
  · simp [hf, Except.mapError, bind, Except.bind] at h
  simp only [hf, Except.mapError, bind, Except.bind] at h
  rcases hs : E2store.splitLast (records.drop 1) with _ | ⟨front0, idx⟩
  · simp only [hs] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [hs] at h
  by_cases hidx : idx.type = DYNAMIC_BLOCK_INDEX
  rotate_left
  · simp [hidx, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_left hidx] at h
  -- The records before the index, without the Accumulator record if there is one.
  generalize hF : (Prod.fst (_ : List E2store.Record × Option E2store.Record)) = front at h
  -- The runs of the parts.
  generalize hH : takeRun COMPRESSED_HEADER front = TH at h
  obtain ⟨headers, f1⟩ := TH
  generalize hB : takeRun COMPRESSED_BODY f1 = TB at h
  obtain ⟨bodies, f2⟩ := TB
  generalize hR : takeRun COMPRESSED_SLIM_RECEIPTS f2 = TR at h
  obtain ⟨receipts, f3⟩ := TR
  generalize hP : takeRun PROOF f3 = TP at h
  obtain ⟨proofs, f4⟩ := TP
  generalize hT : takeRun TOTAL_DIFFICULTY f4 = TT at h
  obtain ⟨tds, others⟩ := TT
  dsimp only at h
  -- The checks, one at a time.
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hnone
  by_cases hpos : 0 < headers.length
  rotate_left
  · rw [ite_eq_right hpos] at h; cases h
  rw [ite_eq_left hpos] at h
  by_cases hmax : headers.length ≤ MAX_ERA1_BLOCKS
  rotate_left
  · rw [ite_eq_right hmax] at h; cases h
  rw [ite_eq_left hmax] at h
  by_cases hbod : bodies.length = headers.length
  rotate_left
  · rw [ite_eq_right hbod] at h; cases h
  rw [ite_eq_left hbod] at h
  rcases hcr : checkPart COMPRESSED_SLIM_RECEIPTS receipts headers.length with e | _
  · rw [hcr] at h; cases h
  rw [hcr] at h
  dsimp only at h
  rcases hcp : checkPart PROOF proofs headers.length with e | _
  · rw [hcp] at h; cases h
  rw [hcp] at h
  dsimp only at h
  rcases hct : checkPart TOTAL_DIFFICULTY tds headers.length with e | _
  · rw [hct] at h; cases h
  rw [hct] at h
  dsimp only at h
  rcases hri : readDynamicIndex idx.data with e | index
  · rw [hri] at h; cases h
  rw [hri] at h
  dsimp only at h
  by_cases hcc : index.componentCount =
      (componentTypes (!receipts.isEmpty) (!tds.isEmpty) !proofs.isEmpty).length
  rotate_left
  · rw [ite_eq_right hcc] at h; cases h
  rw [ite_eq_left hcc] at h
  by_cases hol : index.offsets.length = headers.length
  rotate_left
  · rw [ite_eq_right hol] at h; cases h
  rw [ite_eq_left hol] at h
  by_cases hsn : index.startingNumber % MAX_ERA1_BLOCKS = 0
  rotate_left
  · rw [ite_eq_right hsn] at h; cases h
  rw [ite_eq_left hsn] at h
  generalize hmis : List.findSome? _ (List.range headers.length) = mis at h
  rcases mis with _ | ⟨i, k⟩
  rotate_left
  · cases h
  dsimp only at h
  rcases hrb : readEreBlocks index.startingNumber 0 none (headers.zip (bodies.zip
      ((partOf receipts headers.length).zip ((partOf tds headers.length).zip
        (partOf proofs headers.length))))) with e | blocks
  · rw [hrb] at h; cases h
  rw [hrb] at h
  dsimp only at h
  -- No block of nonzero difficulty after one of zero difficulty.
  rcases hcm : checkMerge 0 false blocks with e | ⟨⟩
  · rw [hcm] at h; cases h
  rw [hcm] at h
  dsimp only at h
  -- The Accumulator record, if any, and the records before it.
  generalize hA : (Prod.snd (_ : List E2store.Record × Option E2store.Record)) = acc at h
  have hfa : front0 = front ++ acc.toList ∧ ∀ a ∈ acc, a.type = ACCUMULATOR := by
    revert hF hA
    split
    · rename_i rest last hl
      split
      · rintro rfl rfl
        exact ⟨E2store.splitLast_eq_some hl, by simpa⟩
      · rintro rfl rfl
        simp
    · rintro rfl rfl
      simp
  clear hF hA
  -- Each offset of the index points at the record of its part.
  have hoff : ∀ i < headers.length, ∀ k
      (hk : k < (componentTypes (!receipts.isEmpty) (!tds.isEmpty) !proofs.isEmpty).length),
      ((bytes.size - 8 - idx.data.size : Nat) : Int) + (index.offsets.getD i []).getD k 0 =
        ((E2store.recordStarts 0 records).getD
          ((if (componentTypes (!receipts.isEmpty) (!tds.isEmpty) !proofs.isEmpty)[k] =
                COMPRESSED_HEADER then 1
            else if (componentTypes (!receipts.isEmpty) (!tds.isEmpty) !proofs.isEmpty)[k] =
                COMPRESSED_BODY then 1 + headers.length
            else if (componentTypes (!receipts.isEmpty) (!tds.isEmpty) !proofs.isEmpty)[k] =
                COMPRESSED_SLIM_RECEIPTS then 1 + 2 * headers.length
            else if (componentTypes (!receipts.isEmpty) (!tds.isEmpty) !proofs.isEmpty)[k] =
                PROOF then 1 + 2 * headers.length + receipts.length
            else 1 + 2 * headers.length + receipts.length + proofs.length) + i) 0 : Nat) := by
    intro i hi k hk
    rw [List.findSome?_eq_none_iff] at hmis
    have hi' := hmis i (List.mem_range.mpr hi)
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hi'
    have hk' := hi' k (List.mem_range.mpr (by simpa using hk))
    simp only [decide_eq_true_eq, Decidable.not_not] at hk'
    generalize componentTypes (!receipts.isEmpty) (!tds.isEmpty) (!proofs.isEmpty) = C at hk hk' ⊢
    have e1 : C.toArray.getD k 0 = C[k] := by simp [Array.getD_eq_getD_getElem?, hk]
    have e2 : ∀ (l : List Nat) j, l.toArray.getD j 0 = l.getD j 0 := by
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    have e3 : ((Array.map List.toArray index.offsets.toArray).getD i #[]).getD k 0 =
        (index.offsets.getD i []).getD k 0 := by
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    rw [e1, e2, e3] at hk'
    exact hk'
  -- A file holds total difficulties exactly when its first block comes before the Merge.
  rcases hctd :
      checkTotalDifficulties (!tds.isEmpty) (preMergeHistory index.startingNumber blocks) with
    e | ⟨⟩
  · rw [hctd] at h; cases h
  rw [hctd] at h
  dsimp only at h
  all_goals
    generalize hma : Option.mapM (m := Except EreError) _ acc = macc at h
    rcases macc with e | accumulator
    · cases h
    dsimp only at h
    cases h
    have hacc : ∀ root, accumulator = some root → tds ≠ [] ∧ preMergeRoot blocks = .ok root := by
      intro root hroot
      subst hroot
      rcases acc with _ | a
      · simp [Option.mapM, pure, Except.pure] at hma
      simp only [Option.mapM] at hma
      by_cases htd0 : tds = []
      · simp [htd0, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hma
      rcases hb : ereBytes32Of a with e | v
      · simp [htd0, hb, Functor.map, Except.map] at hma
      rcases hr : preMergeRoot blocks with e | r
      · simp [htd0, hb, hr, Functor.map, Except.map] at hma
      by_cases hrv : r = v
      · simp [htd0, hb, hr, hrv, pure, Except.pure, Functor.map, Except.map] at hma
        exact ⟨htd0, hma ▸ hrv ▸ rfl⟩
      · simp [htd0, hb, hr, hrv, throw, throwThe, MonadExceptOf.throw, Functor.map,
          Except.map] at hma
    -- The records, in the order of the grammar.
    obtain ⟨hfront, -⟩ := hfa
    rcases records with _ | ⟨version, rest⟩
    · simp [E2store.splitLast] at hs
    have hrest : rest = front0 ++ [idx] := E2store.splitLast_eq_some (by simpa using hs)
    have e1 := takeRun_append COMPRESSED_HEADER front
    have e2 := takeRun_append COMPRESSED_BODY f1
    have e3 := takeRun_append COMPRESSED_SLIM_RECEIPTS f2
    have e4 := takeRun_append PROOF f3
    have e5 := takeRun_append TOTAL_DIFFICULTY f4
    rw [hH] at e1
    rw [hB] at e2
    rw [hR] at e3
    rw [hP] at e4
    rw [hT] at e5
    refine ⟨version :: rest, version, idx, acc, headers, bodies, receipts, proofs, tds, others,
      index, (E2store.decodeFile_eq_ok_iff.mp hf).1, ?_,
      fun r hr => takeRun_type (by rw [hH]; exact hr),
      fun r hr => takeRun_type (by rw [hB]; exact hr),
      fun r hr => takeRun_type (by rw [hR]; exact hr),
      fun r hr => takeRun_type (by rw [hP]; exact hr),
      fun r hr => takeRun_type (by rw [hT]; exact hr), hpos, hmax, hbod,
      checkPart_ok hcr, checkPart_ok hcp, checkPart_ok hct, rfl, hri, hcc, hol, hsn, rfl, rfl,
      hoff, hrb, hctd, hacc, hcm, rfl, fun r hr hm => ?_⟩
    · rw [hrest, hfront, ← e1, ← e2, ← e3, ← e4, ← e5]
      simp
    · -- No other record has a type of the document, as the search for one found none.
      have hn : List.find? (fun x => ERE_TYPES.contains x.type) others = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun o ho => hnone o ho
      have := List.find?_eq_none.mp hn r hr
      simp [hm] at this

/-- In an accepted file, the types of the parts of the index are those of the parts of each block.

Each block holds the receipts, the total difficulty and the proof only if the index names them. -/
theorem decodeEre_components {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere)
    {block : EreBlock} (hb : block ∈ ere.blocks) :
    ere.components =
      componentTypes block.receipts.isSome block.totalDifficulty.isSome block.proof.isSome := by
  obtain ⟨_, _, _, _, headers, bodies, receipts, proofs, tds, others, index, -, -, -, -, -, -, -,
    hpos, hmax, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, hsn, hoffs, hstart, -, hrb, htd,
    hacc, hcm, hoth, hothers⟩ := decodeEre_facts h
  obtain ⟨hbl, hblk⟩ := readEreBlocks_spec hrb
  obtain ⟨-, hpk⟩ := parts_spec rfl hbod hcr hct hcp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨-, h2, h3, h4⟩ := hblk k hk (hbl ▸ hk)
  obtain ⟨_, -, p2, p3, p4⟩ := hpk k (hbl ▸ hk)
  rw [hcomp, h2.trans p2, h3.trans p3, h4.trans p4]

/-- An accepted file holds 1 to 8192 blocks from a multiple of 8192, with an offset list for each.

Each offset list has one offset per part. -/
theorem decodeEre_blocks_length {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere) :
    0 < ere.blocks.length ∧ ere.blocks.length ≤ MAX_ERA1_BLOCKS ∧
      ere.startingNumber % MAX_ERA1_BLOCKS = 0 ∧ ere.offsets.length = ere.blocks.length ∧
      ∀ offsets ∈ ere.offsets, offsets.length = ere.components.length := by
  obtain ⟨_, _, _, _, headers, bodies, receipts, proofs, tds, _, index, -, -, -, -, -, -, -,
    hpos, hmax, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, hsn, hoffs, hstart, -, hrb, htd,
    hacc, -, -⟩ := decodeEre_facts h
  obtain ⟨hbl, -⟩ := readEreBlocks_spec hrb
  obtain ⟨hpl, -⟩ := parts_spec rfl hbod hcr hct hcp
  obtain ⟨-, -, hlen, -⟩ := readDynamicIndex_size hri
  refine ⟨by omega, by omega, hstart ▸ hsn, by rw [hoffs, hol, hbl, hpl], fun o ho => ?_⟩
  rw [hoffs] at ho
  rw [hlen o ho, hcc]

/-- What the data of the record of a part of the block `i`, numbered `number`, holds.

The part is named by the type of its record. -/
def PartHolds (block : EreBlock) (i number : Nat) (type : UInt16) (data : ByteArray) : Prop :=
  -- A header, a body or receipts: the record decompresses to the RLP of that part.
  if type = COMPRESSED_HEADER then Networking.Snappy.decodeFrames data = .ok block.header
  else if type = COMPRESSED_BODY then Networking.Snappy.decodeFrames data = .ok block.body
  else if type = COMPRESSED_SLIM_RECEIPTS then
    ∃ receipts, block.receipts = some receipts ∧
      Networking.Snappy.decodeFrames data = .ok receipts
  -- A total difficulty: the 32 bytes of the record, little-endian.
  else if type = TOTAL_DIFFICULTY then
    ∃ td, ereBytes32Of ⟨TOTAL_DIFFICULTY, data⟩ = .ok td ∧
      block.totalDifficulty = some (BitVec.ofNat 256 (Base.ByteOrder.ofLE td))
  -- A proof: unread at block 0, read from its record at any other block.
  else if type = PROOF then
    ∃ proof, block.proof = some proof ∧
      (number = 0 → proof = .genesis data) ∧ (number ≠ 0 → readProof i ⟨PROOF, data⟩ = .ok proof)
  else False

/-- In an accepted file, the offset of each part of each block finds the record of that part. -/
theorem decodeEre_offset {bytes : ByteArray} {ere : Ere}
    -- The bytes decode to the file `ere`.
    (h : decodeEre bytes = .ok ere)
    -- The place `i` is the place of one of the blocks.
    {i k : Nat} (hi : i < ere.blocks.length)
    -- The place `k` is the place of one of the types of parts.
    (hk : k < ere.components.length) :
    -- There are a position and a length of the data of a record.
    ∃ pos length : Nat,
      -- The offset counts from the index, the last record, 32 bytes plus 8 per offset from the end.
      (pos : Int) =
          ((bytes.size - (32 + 8 * (ere.components.length * ere.blocks.length)) : Nat) : Int) +
            (ere.offsets.getD i []).getD k 0 ∧
        -- The record there has the type of the part `k` and that length of data.
        E2store.readHeader bytes pos = .ok ⟨ere.components[k], length⟩ ∧
        -- Its data holds the part `k` of the block `i`, whose number is the first number plus `i`.
        PartHolds ere.blocks[i] i (ere.startingNumber + i) ere.components[k]
          (bytes.extract (pos + 8) (pos + 8 + length)) := by
  obtain ⟨records, version, idx, acc, headers, bodies, receipts, proofs, tds, others, index, hd,
    hrec, tH, tB, tR, tP, tT, -, -, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, -, hoffs, hstart,
    hoff, hrb, -, -, -, -, -⟩ := decodeEre_facts h
  obtain ⟨hbl, -⟩ := readEreBlocks_spec hrb
  obtain ⟨hpl, hpk⟩ := parts_spec rfl hbod hcr hct hcp
  have hi' : i < headers.length := by omega
  have hmem : ere.components[k] ∈ componentTypes (!receipts.isEmpty) (!tds.isEmpty)
      (!proofs.isEmpty) := by
    rw [← hcomp]
    exact List.getElem_mem hk
  obtain ⟨hj, htype, hhead, hbody, hrc, htdr, hprf⟩ :=
    record_of_part hrec hi' hbod hcr hcp hct tH tB tR tP tT hmem rfl
  obtain ⟨hh, hx⟩ := E2store.record_at hd hj
  obtain ⟨-, -, -, hsz⟩ := readDynamicIndex_size hri
  refine ⟨_, _, ?_, hh.trans (by rw [htype]), ?_⟩
  · rw [← hoff i hi' k hk, hoffs]
    congr 2
    rw [hsz, hcc, hol, hbl, hpl]
    omega
  -- The block read from its tuple, and the parts of that tuple.
  obtain ⟨parent, hrd⟩ := readEreBlocks_each hrb i hi (by omega)
  rw [Nat.zero_add] at hrd
  obtain ⟨hhdr, -⟩ := readEreBlock_spec hrd
  obtain ⟨hbd, hrcp, htdp, hprp⟩ := readEreBlock_parts hrd
  obtain ⟨_, hp1, -⟩ := hpk i (by omega)
  obtain ⟨pb, pr, pt, pp⟩ := parts_records (headers := headers) (bodies := bodies)
    (receipts := receipts) (tds := tds) (proofs := proofs) (k := i) rfl (by omega) (by omega)
  -- The record of the part, by name, and its type.
  rw [hx, hstart]
  obtain ⟨rec, hrecj⟩ : ∃ rec, records.get ⟨_, hj⟩ = rec := ⟨_, rfl⟩
  rw [List.get_eq_getElem] at hrecj
  rw [hrecj] at htype hhead hbody hrc htdr hprf ⊢
  generalize ere.components[k] = ty at htype hhead hbody hrc htdr hprf hmem ⊢
  rcases mem_componentTypes hmem with rfl | rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [PartHolds, ite_eq_left rfl, hhead rfl, ← hp1]
    exact hhdr
  · rw [PartHolds, ite_eq_right (by decide), ite_eq_left rfl]
    obtain ⟨hlt, hre⟩ := List.getElem?_eq_some_iff.mp (hbody rfl)
    rw [← hre, ← pb]
    exact hbd
  · rw [PartHolds, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    obtain ⟨hlt, hre⟩ := List.getElem?_eq_some_iff.mp (hrc rfl)
    rw [← hre]
    exact hrcp _ (pr hlt)
  · rw [PartHolds, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl, ← htype]
    obtain ⟨hlt, hre⟩ := List.getElem?_eq_some_iff.mp (htdr rfl)
    rw [← hre]
    exact htdp _ (pt hlt)
  · rw [PartHolds, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ← htype]
    obtain ⟨hlt, hre⟩ := List.getElem?_eq_some_iff.mp (hprf rfl)
    rw [← hre]
    exact hprp _ (pp hlt)

/-- The header of each block of an accepted file decodes to one RLP item.

That item carries the number of its place, from the first number of the index.

It carries the difficulty of the block. -/
theorem decodeEre_header {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere)
    {k : Nat} (hk : k < ere.blocks.length) :
    ∃ item, Rlp.decode ere.blocks[k].header = .ok item ∧
      Execution.Network.headerNumber item = .ok (ere.startingNumber + k) ∧
      Execution.Network.headerDifficulty item = .ok ere.blocks[k].difficulty := by
  obtain ⟨_, _, _, _, headers, bodies, receipts, proofs, tds, _, index, -, -, -, -, -, -, -,
    hpos, hmax, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, hsn, hoffs, hstart, -, hrb, htd,
    hacc, -, -⟩ := decodeEre_facts h
  obtain ⟨item, hi, hnum, hd, -⟩ := readEreBlocks_chain hrb hk
  exact ⟨item, hi, by rw [hnum, hstart, Nat.zero_add], hd⟩

/-- In an accepted file, each block after the first names the hash of the header before. -/
theorem decodeEre_parent {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere)
    {k : Nat} (hk : k + 1 < ere.blocks.length) {item : Rlp.Item}
    (hi : Rlp.decode ere.blocks[k + 1].header = .ok item) :
    Execution.Network.headerParent item =
      .ok (Cryptography.Hash.Keccak.keccak256 ere.blocks[k].header) := by
  obtain ⟨_, _, _, _, headers, bodies, receipts, proofs, tds, _, index, -, -, -, -, -, -, -,
    hpos, hmax, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, hsn, hoffs, hstart, -, hrb, htd,
    hacc, -, -⟩ := decodeEre_facts h
  obtain ⟨item', hi', -, -, -, hj⟩ := readEreBlocks_chain hrb hk
  cases hi.symm.trans hi'
  exact (hj k rfl).1

/-- In an accepted file with total difficulties, each block after the first adds its difficulty.

After the Merge the difficulty is zero, so the total stays the final one. -/
theorem decodeEre_totalDifficulty {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere)
    {k : Nat} (hk : k + 1 < ere.blocks.length) {before after : Base.U256}
    (hb : ere.blocks[k].totalDifficulty = some before)
    (ha : ere.blocks[k + 1].totalDifficulty = some after) :
    after.toNat = before.toNat + ere.blocks[k + 1].difficulty := by
  obtain ⟨_, _, _, _, headers, bodies, receipts, proofs, tds, _, index, -, -, -, -, -, -, -,
    hpos, hmax, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, hsn, hoffs, hstart, -, hrb, htd,
    hacc, -, -⟩ := decodeEre_facts h
  obtain ⟨_, -, -, -, -, hj⟩ := readEreBlocks_chain hrb hk
  exact (hj k rfl).2 before after hb ha

/-- In an accepted file from block 0 with total difficulties, the first is its difficulty. -/
theorem decodeEre_totalDifficulty_zero {bytes : ByteArray} {ere : Ere}
    (h : decodeEre bytes = .ok ere) (hs : ere.startingNumber = 0) (hk : 0 < ere.blocks.length)
    {td : Base.U256} (ht : ere.blocks[0].totalDifficulty = some td) :
    td.toNat = ere.blocks[0].difficulty := by
  obtain ⟨_, _, _, _, headers, bodies, receipts, proofs, tds, _, index, -, -, -, -, -, -, -,
    hpos, hmax, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, hsn, hoffs, hstart, -, hrb, htd,
    hacc, -, -⟩ := decodeEre_facts h
  obtain ⟨_, -, -, -, h0, -⟩ := readEreBlocks_chain hrb hk
  exact (h0 rfl).2 rfl (hstart ▸ hs) td ht

/-- The total difficulties of an accepted file: in every block or none, and needed by the root.

A file holds them exactly when it holds history before the Merge, and then starts before it. -/
private theorem decodeEre_tds {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere) :
    ∃ tds : List E2store.Record,
      (∀ block ∈ ere.blocks, block.totalDifficulty.isSome = !tds.isEmpty) ∧
      (tds ≠ [] → ∀ first, ere.blocks.head? = some first → first.difficulty ≠ 0) ∧
      (∀ root, ere.accumulator = some root → tds ≠ [] ∧ preMergeRoot ere.blocks = .ok root) ∧
      (∀ p, preMergeHistory ere.startingNumber ere.blocks = some p → (!tds.isEmpty) = p) := by
  obtain ⟨_, _, _, _, _, _, _, _, tds, _, _, -, -, -, -, -, -, -, -, -, hbod, hcr, hcp, hct, -,
    -, -, -, -, -, -, -, hrb, hctd, hacc, hcm, -, -⟩ := decodeEre_facts h
  have hpre := checkTotalDifficulties_spec hctd
  have htd : tds ≠ [] → ∀ first, ere.blocks.head? = some first → first.difficulty ≠ 0 :=
    fun hne first hfirst => by
      refine difficulty_ne_zero_of_preMergeHistory (start := ere.startingNumber) hcm
        (fun hf => ?_) hfirst
      have := hpre false hf
      cases tds <;> simp_all
  obtain ⟨hbl, hblk⟩ := readEreBlocks_spec hrb
  obtain ⟨-, hpk⟩ := parts_spec rfl hbod hcr hct hcp
  refine ⟨tds, fun block hm => ?_, htd, hacc, hpre⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  exact (hblk k hk (hbl ▸ hk)).2.2.1.trans (hpk k (hbl ▸ hk)).2.2.2.1

/-- An accepted file that holds total difficulties starts with a block before the Merge. -/
theorem decodeEre_totalDifficulty_preMerge {bytes : ByteArray} {ere : Ere}
    (h : decodeEre bytes = .ok ere) {block first : EreBlock} (hb : block ∈ ere.blocks)
    (ht : block.totalDifficulty.isSome) (hf : ere.blocks.head? = some first) :
    first.difficulty ≠ 0 := by
  obtain ⟨tds, hsome, htd, -⟩ := decodeEre_tds h
  have hne : tds ≠ [] := by
    have := (hsome block hb).symm.trans ht
    simpa using this
  exact htd hne first hf

/-- A block of an accepted file holds a total difficulty exactly with pre-Merge history, if told.

EthLib does not count the genesis block, since a proof of stake chain may give it a difficulty. -/
theorem decodeEre_totalDifficulty_iff {bytes : ByteArray} {ere : Ere}
    (h : decodeEre bytes = .ok ere) {p : Bool}
    (hp : preMergeHistory ere.startingNumber ere.blocks = some p) {block : EreBlock}
    (hb : block ∈ ere.blocks) : block.totalDifficulty.isSome = p := by
  obtain ⟨tds, hsome, -, -, hpre⟩ := decodeEre_tds h
  rw [hsome block hb, hpre p hp]

/-- In an accepted file, every block after a block of zero difficulty has zero difficulty.

So the blocks before the Merge, those of nonzero difficulty, come first. -/
theorem decodeEre_merge {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere)
    {j k : Nat} (hjk : j < k) (hk : k < ere.blocks.length)
    (hj : ere.blocks[j].difficulty = 0) : ere.blocks[k].difficulty = 0 := by
  obtain ⟨_, _, _, _, headers, bodies, receipts, proofs, tds, others, index, -, -, -, -, -, -, -,
    hpos, hmax, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, hsn, hoffs, hstart, -, hrb, htd,
    hacc, hcm, hoth, hothers⟩ := decodeEre_facts h
  exact (checkMerge_spec hcm).2 j k hjk hk hj

/-- No other record of an accepted file has a type of the ere document. -/
theorem decodeEre_others {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere)
    {record : E2store.Record} (hr : record ∈ ere.others) : record.type ∉ ERE_TYPES := by
  obtain ⟨_, _, _, _, headers, bodies, receipts, proofs, tds, others, index, -, -, -, -, -, -, -,
    hpos, hmax, hbod, hcr, hcp, hct, hcomp, hri, hcc, hol, hsn, hoffs, hstart, -, hrb, htd,
    hacc, hcm, hoth, hothers⟩ := decodeEre_facts h
  exact hothers record (hoth ▸ hr)

/-- The accumulator of an accepted file comes with the total difficulties.

It is the SSZ root of a list with one entry per block before the Merge, of nonzero difficulty.

The entry of a block is the Keccak-256 hash of its header and its total difficulty. -/
theorem decodeEre_accumulator {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere)
    {root : Base.Bytes32} (ha : ere.accumulator = some root) :
    (∀ block ∈ ere.blocks, block.totalDifficulty.isSome) ∧ preMergeRoot ere.blocks = .ok root := by
  obtain ⟨tds, hsome, -, hacc, -⟩ := decodeEre_tds h
  obtain ⟨hne, hroot⟩ := hacc root ha
  refine ⟨fun block hb => ?_, hroot⟩
  rw [hsome block hb]
  simpa using hne

/-- The blocks of an accepted file are read, as a chain, from some records each. -/
theorem decodeEre_readBlocks {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere) :
    ∃ parts : List BlockRecords,
      readEreBlocks ere.startingNumber 0 none parts = .ok ere.blocks := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hstart, -, hrb, -⟩ := decodeEre_facts h
  exact ⟨_, hstart ▸ hrb⟩

/-- In an accepted file, no block of nonzero difficulty follows a block of zero difficulty. -/
theorem decodeEre_checkMerge {bytes : ByteArray} {ere : Ere} (h : decodeEre bytes = .ok ere) :
    checkMerge 0 false ere.blocks = .ok () := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hcm, -⟩ := decodeEre_facts h
  exact hcm

/-- The first number of an accepted file is below `2^64`, as the index holds it in 8 bytes. -/
theorem decodeEre_startingNumber_lt {bytes : ByteArray} {ere : Ere}
    (h : decodeEre bytes = .ok ere) : ere.startingNumber < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hri, -, -, -,
    -, hstart, -⟩ := decodeEre_facts h
  exact hstart ▸ (readDynamicIndex_bounds hri).1

end EthLib.Execution.History
