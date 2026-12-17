module

public import EthLib.Consensus.DataAvailability.Column
import EthLib.Consensus.Proofs.DataAvailability.Column
import EthLib.Consensus.Proofs.ForkSchedule
import EthLib.Consensus.Proofs.Types
import EthLib.Serialization.Proofs.Ssz.Codec.Bounds
import EthLib.Serialization.Proofs.Ssz.Typed.ForkKind

/-!
# Proofs: the largest size of a partial sidecar

From Gloas, a serialized partial sidecar never exceeds the largest size.

Its bitmap, its cells and its proofs must each number at most the largest blob limit.

The blob limit of any epoch is at most the largest one, so it bounds them too.

Some sidecar that covers the largest blob limit has exactly that size.

So the largest size is the greatest serialized size of a sidecar within the largest limit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Cryptography.Kzg Cryptography.Kzg.Constants

/-- From the switch, a fork-chosen list of fixed-size elements takes their width for each. -/
private theorem size_of_serialize_forkList {α : Type} [SszType α] [LawfulSszType α]
    {width : Nat} (fixed : (SszType.desc α).fixedSize = some width) {switch fork : Fork}
    {limit : Nat} (after : switch ≤ fork) {l : ForkList switch fork α limit (some limit)}
    {bytes : ByteArray} (wrote : SszType.serialize l = .ok bytes) :
    bytes.size = l.data.size * width := by
  have shape : SszType.desc (ForkList switch fork α limit (some limit)) =
      .progressiveList (SszType.desc α) (some limit) := by
    simp [SszType.desc, after]
  rw [SszType.serialize_ok_iff, shape] at wrote
  have represented := representable_of_serialize _ _ _ wrote
  generalize bytes.size = size at represented
  cases represented with
  | progressiveList each bounded =>
    rename_i sizes
    have widths : ∀ value ∈ l.data.toList.map SszType.toValue,
        fieldSize (SszType.desc α) (sizes value) = width := by
      intro value member
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
      obtain ⟨part, encoded, sized⟩ := (each _ member).serialize (LawfulSszType.fits a)
      rw [fieldSize, offsetWidth_of_fixedSize fixed, ← sized]
      exact serialize_size_of_wellFormed LawfulSszType.wellFormed (LawfulSszType.fits a) fixed
        encoded
    rw [List.map_congr_left widths]
    simp [Function.comp_def, List.sum_replicate]

/-- From the switch, a fork-chosen bitlist takes a byte for each eight bits and the delimiter. -/
private theorem size_of_serialize_forkBitlist {switch fork : Fork} {limit : Nat}
    (after : switch ≤ fork) {b : ForkBitlist switch fork limit (some limit)} {bytes : ByteArray}
    (wrote : SszType.serialize b = .ok bytes) : bytes.size = (b.bits.size + 8) / 8 := by
  have shape : SszType.desc (ForkBitlist switch fork limit (some limit)) =
      .progressiveBitList (some limit) := by
    simp [SszType.desc, after]
  rw [SszType.serialize_ok_iff, shape] at wrote
  change Serialization.Ssz.serialize _ (.bits b.bits) = _ at wrote
  have represented := representable_of_serialize _ _ _ wrote
  generalize bytes.size = size at represented
  cases represented
  rfl

/-- From Gloas, a serialized partial sidecar has three offsets, then its bitmap, cells and proofs.

It stays under `2^32` bytes. -/
private theorem size_of_serialize_partialSidecar {preset : Preset} {fork : Fork}
    (gloas : .glamsterdam ≤ fork) {sidecar : PartialDataColumnSidecar preset fork}
    {data : ByteArray} (wrote : SszType.serialize sidecar = .ok data) :
    data.size = 12 + (sidecar.cellsPresentBitmap.bits.size + 8) / 8 +
        sidecar.partialColumn.data.size * BYTES_PER_CELL +
        sidecar.kzgProofs.data.size * BYTES_PER_PROOF ∧
      data.size < 2 ^ 32 := by
  have absent : ¬fork < .glamsterdam := not_lt_of_switch gloas
  change encodeStruct (sidecar.cellsPresentBitmap, sidecar.partialColumn, sidecar.kzgProofs,
    sidecar.header) = _ at wrote
  simp only [encodeStruct, SszFields.encodes, SszFields.descs, absent, ↓reduceDIte, ↓reduceIte]
    at wrote
  cases bitmapWrote : SszType.encode sidecar.cellsPresentBitmap with
  | error fault => simp [bitmapWrote, bind, Except.bind] at wrote
  | ok bitmapBytes =>
  cases cellsWrote : SszType.encode sidecar.partialColumn with
  | error fault => simp [bitmapWrote, cellsWrote, bind, Except.bind] at wrote
  | ok cellsBytes =>
  cases proofsWrote : SszType.encode sidecar.kzgProofs with
  | error fault => simp [bitmapWrote, cellsWrote, proofsWrote, bind, Except.bind] at wrote
  | ok proofsBytes =>
  simp only [bitmapWrote, cellsWrote, proofsWrote, bind, Except.bind, pure, Except.pure] at wrote
  have bitmapVaries : (SszType.desc (CellsBitList preset fork)).isFixed = false := by
    simp [SszType.desc, gloas, Desc.isFixed, Desc.fixedSize]
  have cellsVary : (SszType.desc (ForkList Fork.glamsterdam fork Cell
      preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
      (some preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat))).isFixed = false := by
    simp [SszType.desc, gloas, Desc.isFixed, Desc.fixedSize]
  have proofsVary : (SszType.desc (ForkList Fork.glamsterdam fork KZGProof
      preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
      (some preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat))).isFixed = false := by
    simp [SszType.desc, gloas, Desc.isFixed, Desc.fixedSize]
  have size := assemble_size _ _ _ wrote
  have nameable := assemble_nameable _ _ _ wrote
  simp only [List.map_cons, List.map_nil, bitmapVaries, cellsVary, proofsVary, List.zip_cons_cons,
    List.zip_nil_right, headWidth_cons, bodyWidth_cons_variable, headWidth_nil, bodyWidth_nil,
    Bool.false_eq_true, ↓reduceIte, bytesPerOffset] at size nameable
  have bitmapSize := size_of_serialize_forkBitlist gloas bitmapWrote
  have cellsSize := size_of_serialize_forkList (width := BYTES_PER_CELL) rfl gloas cellsWrote
  have proofsSize := size_of_serialize_forkList (width := BYTES_PER_PROOF) rfl gloas proofsWrote
  omega

/-- The fewest bytes of a partial sidecar at Gloas: three offsets and an empty bitmap. -/
private theorem minSize_partialDataColumnSidecar {preset : Preset} :
    (SszType.desc (PartialDataColumnSidecar preset .glamsterdam)).minSize = 13 :=
  rfl

/-- From Gloas, a serialized partial sidecar is no longer than the largest size of one. -/
theorem serialize_size_le_computeMaxPartialDataColumnSidecarSize_of_largest {preset : Preset}
    -- The fork is Gloas or later.
    {config : Config} {fork : Fork} (gloas : .glamsterdam ≤ fork)
    -- A partial sidecar, and the bytes it serializes to.
    {sidecar : PartialDataColumnSidecar preset fork} {data : ByteArray}
    -- Its bitmap has at most as many bits as the largest blob limit.
    (bits : sidecar.cellsPresentBitmap.bits.size ≤ config.largestBlobLimit.toNat)
    -- It holds at most that many cells.
    (cells : sidecar.partialColumn.data.size ≤ config.largestBlobLimit.toNat)
    -- It holds at most that many proofs.
    (proofs : sidecar.kzgProofs.data.size ≤ config.largestBlobLimit.toNat)
    -- The sidecar serializes to `data`.
    (wrote : SszType.serialize sidecar = .ok data) :
    -- Those bytes are no more than the largest size of a partial sidecar.
    data.size ≤ (computeMaxPartialDataColumnSidecarSize preset config).toNat := by
  have size := size_of_serialize_partialSidecar gloas wrote
  have moreCells := Nat.mul_le_mul_right BYTES_PER_CELL cells
  have moreProofs := Nat.mul_le_mul_right BYTES_PER_PROOF proofs
  have moreBits := Nat.div_le_div_right (c := 8) bits
  have max : 2 ^ 32 ≤ UINT64_MAX.toNat := by decide
  rw [toNat_computeMaxPartialDataColumnSidecarSize, minSize_partialDataColumnSidecar, Nat.mul_add]
  omega

/-- From Gloas, a serialized partial sidecar is no longer than the largest size of one. -/
theorem serialize_size_le_computeMaxPartialDataColumnSidecarSize {preset : Preset}
    -- The fork is Gloas or later, and `epoch` is any epoch.
    {config : Config} {fork : Fork} (gloas : .glamsterdam ≤ fork) (epoch : Epoch)
    -- A partial sidecar, and the bytes it serializes to.
    {sidecar : PartialDataColumnSidecar preset fork} {data : ByteArray}
    -- Its bitmap has at most as many bits as the blob limit of that epoch.
    (bits : sidecar.cellsPresentBitmap.bits.size ≤
      (config.getBlobParameters epoch).maxBlobsPerBlock.toNat)
    -- It holds at most that many cells.
    (cells : sidecar.partialColumn.data.size ≤
      (config.getBlobParameters epoch).maxBlobsPerBlock.toNat)
    -- It holds at most that many proofs.
    (proofs : sidecar.kzgProofs.data.size ≤
      (config.getBlobParameters epoch).maxBlobsPerBlock.toNat)
    -- The sidecar serializes to `data`.
    (wrote : SszType.serialize sidecar = .ok data) :
    -- Those bytes are no more than the largest size of a partial sidecar.
    data.size ≤ (computeMaxPartialDataColumnSidecarSize preset config).toNat := by
  have largest := UInt64.le_iff_toNat_le.mp
    (Config.getBlobParameters_le_largestBlobLimit (config := config) epoch)
  exact serialize_size_le_computeMaxPartialDataColumnSidecarSize_of_largest gloas
    (bits.trans largest) (cells.trans largest) (proofs.trans largest) wrote

/-- A value of a byte-vector type has the size of the vector, when an offset can point past it. -/
private theorem representable_of_byteVector {α : Type} [SszType α] [LawfulSszType α]
    {width : Nat} (shape : SszType.desc α = .byteVector width) (small : width < 2 ^ 32) (a : α) :
    Representable (SszType.desc α) (SszType.toValue a) width := by
  have fit := LawfulSszType.fits a
  rw [shape] at fit ⊢
  generalize SszType.toValue a = value at fit
  cases fit with
  | byteVector exact =>
    rename_i data
    exact exact ▸ Representable.byteVector width data (exact ▸ small)

/-- From the switch, a fork-chosen list of byte vectors under `2^32` bytes serializes. -/
private theorem serialize_forkList_ok {α : Type} [SszType α] [LawfulSszType α] {width : Nat}
    (shape : SszType.desc α = .byteVector width) (small : width < 2 ^ 32) {switch fork : Fork}
    {limit : Nat} (after : switch ≤ fork) (l : ForkList switch fork α limit (some limit))
    (room : l.data.size * width < 2 ^ 32) : ∃ bytes, SszType.serialize l = .ok bytes := by
  have fixed : (SszType.desc α).fixedSize = some width := by
    rw [shape]
    rfl
  have listShape : SszType.desc (ForkList switch fork α limit (some limit)) =
      .progressiveList (SszType.desc α) (some limit) := by
    simp [SszType.desc, after]
  have each : ∀ value ∈ l.data.toList.map SszType.toValue,
      Representable (SszType.desc α) value ((fun _ => width) value) := by
    intro value member
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
    exact representable_of_byteVector shape small a
  have widths : ((l.data.toList.map SszType.toValue).map fun value =>
      fieldSize (SszType.desc α) ((fun _ => width) value)).sum = l.data.size * width := by
    simp [fieldSize, offsetWidth_of_fixedSize fixed, Function.comp_def, List.sum_replicate]
  have fit := LawfulSszType.fits l
  rw [listShape] at fit
  obtain ⟨bytes, encoded, -⟩ := (Representable.progressiveList each (widths ▸ room)).serialize fit
  exact ⟨bytes, SszType.serialize_ok_iff.mpr (by rw [listShape]; exact encoded)⟩

/-- From the switch, a fork-chosen bitlist always serializes. -/
private theorem serialize_forkBitlist_ok {switch fork : Fork} {limit : Nat}
    (after : switch ≤ fork) (b : ForkBitlist switch fork limit (some limit)) :
    ∃ bytes, SszType.serialize b = .ok bytes := by
  have shape : SszType.desc (ForkBitlist switch fork limit (some limit)) =
      .progressiveBitList (some limit) := by
    simp [SszType.desc, after]
  have fit := LawfulSszType.fits b
  rw [shape] at fit
  obtain ⟨bytes, encoded, -⟩ := (Representable.progressiveBitList (some limit) b.bits).serialize fit
  exact ⟨bytes, SszType.serialize_ok_iff.mpr (by rw [shape]; exact encoded)⟩

/-- From Gloas, some sidecar that covers the largest blob limit serializes to the largest size. -/
theorem exists_serialize_size_eq_computeMaxPartialDataColumnSidecarSize {preset : Preset}
    -- The fork is Gloas or later.
    {config : Config} {fork : Fork} (gloas : .glamsterdam ≤ fork)
    -- The lists of a sidecar can hold the largest blob limit of elements.
    (fits : config.largestBlobLimit.toNat ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat)
    -- The largest size stays under `2^32` bytes, so that each offset fits in four bytes.
    (room : 13 + config.largestBlobLimit.toNat / 8 +
      config.largestBlobLimit.toNat * (BYTES_PER_CELL + BYTES_PER_PROOF) < 2 ^ 32) :
    -- Some sidecar serializes to some bytes `data`.
    ∃ (sidecar : PartialDataColumnSidecar preset fork) (data : ByteArray),
      -- Its bitmap has exactly as many bits as the largest blob limit.
      sidecar.cellsPresentBitmap.bits.size = config.largestBlobLimit.toNat ∧
        -- It holds that many cells and that many proofs.
        sidecar.partialColumn.data.size = config.largestBlobLimit.toNat ∧
        sidecar.kzgProofs.data.size = config.largestBlobLimit.toNat ∧
        -- It serializes to `data`.
        SszType.serialize sidecar = .ok data ∧
        -- Those bytes are exactly the largest size of a partial sidecar.
        data.size = (computeMaxPartialDataColumnSidecarSize preset config).toNat := by
  have absent : ¬fork < .glamsterdam := not_lt_of_switch gloas
  rw [Nat.mul_add] at room
  -- Clear bits, default cells and default proofs, as many as the largest limit, and no header.
  let sidecar : PartialDataColumnSidecar preset fork :=
    ⟨⟨Array.replicate config.largestBlobLimit.toNat false, by
        rw [Array.size_replicate]; exact withinBound_forkLimit_same fits⟩,
      ⟨Array.replicate config.largestBlobLimit.toNat default, by
        rw [Array.size_replicate]; exact withinBound_forkLimit_same fits⟩,
      ⟨Array.replicate config.largestBlobLimit.toNat default, by
        rw [Array.size_replicate]; exact withinBound_forkLimit_same fits⟩,
      fun before => absurd before absent⟩
  obtain ⟨bitmapBytes, bitmapWrote⟩ := serialize_forkBitlist_ok gloas sidecar.cellsPresentBitmap
  obtain ⟨cellsBytes, cellsWrote⟩ := serialize_forkList_ok (width := BYTES_PER_CELL) rfl
    (by decide) gloas sidecar.partialColumn (by simp [sidecar]; omega)
  obtain ⟨proofsBytes, proofsWrote⟩ := serialize_forkList_ok (width := BYTES_PER_PROOF) rfl
    (by decide) gloas sidecar.kzgProofs (by simp [sidecar]; omega)
  have bitmapSize := size_of_serialize_forkBitlist gloas bitmapWrote
  have cellsSize := size_of_serialize_forkList (width := BYTES_PER_CELL) rfl gloas cellsWrote
  have proofsSize := size_of_serialize_forkList (width := BYTES_PER_PROOF) rfl gloas proofsWrote
  simp only [sidecar, Array.size_replicate] at bitmapSize cellsSize proofsSize
  have bitmapEncoded : SszType.encode sidecar.cellsPresentBitmap = .ok bitmapBytes := bitmapWrote
  have cellsEncoded : SszType.encode sidecar.partialColumn = .ok cellsBytes := cellsWrote
  have proofsEncoded : SszType.encode sidecar.kzgProofs = .ok proofsBytes := proofsWrote
  have bitmapVaries : (SszType.desc (CellsBitList preset fork)).isFixed = false := by
    simp [SszType.desc, gloas, Desc.isFixed, Desc.fixedSize]
  have cellsVary : (SszType.desc (ForkList Fork.glamsterdam fork Cell
      preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
      (some preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat))).isFixed = false := by
    simp [SszType.desc, gloas, Desc.isFixed, Desc.fixedSize]
  have proofsVary : (SszType.desc (ForkList Fork.glamsterdam fork KZGProof
      preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
      (some preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat))).isFixed = false := by
    simp [SszType.desc, gloas, Desc.isFixed, Desc.fixedSize]
  -- The three parts and their offsets stay under `2^32` bytes, so the sidecar serializes.
  obtain ⟨data, wrote⟩ : ∃ data, SszType.serialize sidecar = .ok data := by
    change ∃ data, encodeStruct (sidecar.cellsPresentBitmap, sidecar.partialColumn,
      sidecar.kzgProofs, sidecar.header) = _
    simp only [encodeStruct, SszFields.encodes, SszFields.descs, absent, ↓reduceDIte,
      ↓reduceIte, bitmapEncoded, cellsEncoded, proofsEncoded, bind, Except.bind, pure,
      Except.pure, assemble_eq, List.map_cons, List.map_nil, bitmapVaries, cellsVary,
      proofsVary, List.zip_cons_cons, List.zip_nil_right, headWidth_cons,
      bodyWidth_cons_variable, headWidth_nil, bodyWidth_nil, Bool.false_eq_true,
      bytesPerOffset]
    split
    · omega
    · exact ⟨_, rfl⟩
  refine ⟨sidecar, data, Array.size_replicate .., Array.size_replicate ..,
    Array.size_replicate .., wrote, ?_⟩
  have size := (size_of_serialize_partialSidecar gloas wrote).1
  simp only [sidecar, Array.size_replicate] at size
  have max : 2 ^ 32 ≤ UINT64_MAX.toNat := by decide
  rw [toNat_computeMaxPartialDataColumnSidecarSize, minSize_partialDataColumnSidecar, Nat.mul_add]
  omega

/-- From Gloas, the largest size of a partial sidecar is the largest serialized size of one. -/
theorem computeMaxPartialDataColumnSidecarSize_greatest {preset : Preset} {config : Config}
    -- The fork is Gloas or later.
    {fork : Fork} (gloas : .glamsterdam ≤ fork)
    -- The lists of a sidecar can hold the largest blob limit of elements.
    (fits : config.largestBlobLimit.toNat ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat)
    -- The largest size stays under `2^32` bytes, so that each offset fits in four bytes.
    (room : 13 + config.largestBlobLimit.toNat / 8 +
      config.largestBlobLimit.toNat * (BYTES_PER_CELL + BYTES_PER_PROOF) < 2 ^ 32) :
    -- First, take any sidecar and any bytes `data`.
    (∀ (sidecar : PartialDataColumnSidecar preset fork) (data : ByteArray),
      -- Its bitmap has at most as many bits as the largest blob limit.
      sidecar.cellsPresentBitmap.bits.size ≤ config.largestBlobLimit.toNat →
      -- It holds at most that many cells and that many proofs.
      sidecar.partialColumn.data.size ≤ config.largestBlobLimit.toNat →
      sidecar.kzgProofs.data.size ≤ config.largestBlobLimit.toNat →
      -- It serializes to `data`.
      SszType.serialize sidecar = .ok data →
      -- Then those bytes are no more than the largest size of a partial sidecar.
      data.size ≤ (computeMaxPartialDataColumnSidecarSize preset config).toNat) ∧
    -- Second, some sidecar serializes to some bytes `data`.
    ∃ (sidecar : PartialDataColumnSidecar preset fork) (data : ByteArray),
      -- Its bitmap has at most as many bits as the largest blob limit.
      sidecar.cellsPresentBitmap.bits.size ≤ config.largestBlobLimit.toNat ∧
        -- It holds at most that many cells and that many proofs.
        sidecar.partialColumn.data.size ≤ config.largestBlobLimit.toNat ∧
        sidecar.kzgProofs.data.size ≤ config.largestBlobLimit.toNat ∧
        -- It serializes to `data`.
        SszType.serialize sidecar = .ok data ∧
        -- Those bytes reach the largest size exactly.
        data.size = (computeMaxPartialDataColumnSidecarSize preset config).toNat := by
  refine ⟨fun _ _ bits cells proofs wrote =>
    serialize_size_le_computeMaxPartialDataColumnSidecarSize_of_largest gloas bits cells proofs
      wrote, ?_⟩
  obtain ⟨sidecar, data, bits, cells, proofs, wrote, size⟩ :=
    exists_serialize_size_eq_computeMaxPartialDataColumnSidecarSize gloas fits room
  exact ⟨sidecar, data, bits.le, cells.le, proofs.le, wrote, size⟩
