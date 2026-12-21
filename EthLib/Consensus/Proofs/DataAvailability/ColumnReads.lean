module

public import EthLib.Consensus.DataAvailability.Column
public import EthLib.Consensus.Transition.Execution
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.DataAvailability.Column
import EthLib.Cryptography.Proofs.Kzg.VersionedHash

/-!
# Proofs: the rows of the matrix, the build of the column sidecars and the versioned hashes

A row of the matrix holds the cells and the proofs of one extended blob, column by column.

The column sidecars of a block are built from the rows of its blobs.

A build succeeds when the rows match the commitments and each row reaches every column.

The limit of a request is every column of the most blocks, as an exact product.

The versioned hash of a commitment is the version of KZG, then 31 bytes of its SHA-256 hash.

The Deneb beacon chain specification gives this hash, §Helpers, Misc.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The limit of a request is the exact product of its two factors. -/
theorem computeMaxRequestDataColumnSidecars_eq {preset : Preset} {config : Config} :
    computeMaxRequestDataColumnSidecars preset config =
      config.MAX_REQUEST_BLOCKS_DENEB.toNat * preset.NUMBER_OF_COLUMNS.toNat :=
  rfl

/-- The checked 64-bit product gives `c` exactly when the limit is below `2^64` and equals `c`. -/
theorem mulChecked_eq_ok_iff_computeMaxRequestDataColumnSidecars {preset : Preset}
    {config : Config} {c : UInt64} :
    Uint64.mulChecked config.MAX_REQUEST_BLOCKS_DENEB preset.NUMBER_OF_COLUMNS = .ok c ↔
      computeMaxRequestDataColumnSidecars preset config < 2 ^ 64 ∧
        c.toNat = computeMaxRequestDataColumnSidecars preset config :=
  Uint64.mulChecked_ok_iff

open Cryptography.Kzg in
/-- The row of a blob is computed exactly when its cells and proofs are, and it is their row. -/
theorem computeMatrixRow_eq_ok_iff {setup : TrustedSetup} {blob : Blob} {row : Nat}
    {entries : List MatrixEntry} :
    computeMatrixRow setup blob row = .ok entries ↔
      ∃ cells proofs, computeCellsAndKzgProofs setup blob = .ok (cells, proofs) ∧
        entries = matrixRowOfCells row.toUInt64 cells proofs := by
  unfold computeMatrixRow
  cases computeCellsAndKzgProofs setup blob with
  | error e => simp [bind, Except.bind]
  | ok pair =>
    obtain ⟨cells, proofs⟩ := pair
    simp [bind, Except.bind, pure, Except.pure, eq_comm]

open Cryptography.Kzg in
/-- The row of a blob fails exactly with the error of its cells and proofs. -/
theorem computeMatrixRow_eq_error_iff {setup : TrustedSetup} {blob : Blob} {row : Nat}
    {error : KzgError} :
    computeMatrixRow setup blob row = .error error ↔
      computeCellsAndKzgProofs setup blob = .error error := by
  unfold computeMatrixRow
  cases computeCellsAndKzgProofs setup blob with
  | error e => simp [bind, Except.bind]
  | ok pair => simp [bind, Except.bind, pure, Except.pure]

open Cryptography.Kzg in
/-- Two sidecars with the same fields, the cells and proofs read through their data, are equal. -/
private theorem sidecar_eq {preset : Preset} {fork : Fork} {a b : DataColumnSidecar preset fork}
    (index : a.index = b.index) (column : a.column.data = b.column.data)
    (commitments : a.kzgCommitments = b.kzgCommitments)
    (proofs : a.kzgProofs.data = b.kzgProofs.data)
    (header : a.signedBlockHeader = b.signedBlockHeader)
    (branch : a.kzgCommitmentsInclusionProof = b.kzgCommitmentsInclusionProof)
    (slot : a.slot = b.slot) (root : a.beaconBlockRoot = b.beaconBlockRoot) : a = b := by
  rcases a with ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, _, _, _, _⟩
  rcases b with ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, _, _, _, _⟩
  simp_all

/-- Two arrays whose elements read as options are the same are equal. -/
private theorem array_eq_of_map_some {α : Type} {a b : Array α}
    (same : a.toList.map some = b.toList.map some) : a = b :=
  Array.toList_inj.mp (List.map_injective_iff.mpr (Option.some_injective α) same)

open Cryptography.Kzg in
/-- The build of the column sidecars of a block, in full. -/
theorem getDataColumnSidecars_eq_ok_iff {preset : Preset} {fork : Fork}
    -- Before Gloas, the signed header, the commitments and their branch of the block.
    {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    -- From Gloas, the root and the slot of the block.
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    -- The cells and proofs of each blob, one row per blob, and a list of sidecars.
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)} :
    -- The build gives these sidecars exactly when the facts below hold.
    getDataColumnSidecars preset header commitments branch root slot rows = .ok sidecars ↔
      -- Before Gloas, there must be one row per commitment.
      (∀ beforeGloas : fork < .glamsterdam, rows.length = (commitments beforeGloas).data.size) ∧
      -- When there is a row and a column, two conditions hold.
      (rows ≠ [] → preset.NUMBER_OF_COLUMNS.toNat ≠ 0 →
        -- Each row must reach every column, with a cell and a proof.
        (∀ row ∈ rows, preset.NUMBER_OF_COLUMNS.toNat ≤ row.1.size ∧
          preset.NUMBER_OF_COLUMNS.toNat ≤ row.2.size) ∧
        -- The rows must fit in a sidecar.
        rows.length ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) ∧
      -- The sidecars then number one per column, or none with no row.
      sidecars.length = (if rows = [] then 0 else preset.NUMBER_OF_COLUMNS.toNat) ∧
      -- Entry `i` holds column `i`.
      ∀ (i : Nat) (inside : i < sidecars.length),
        -- Entry `i` has index `i`.
        sidecars[i].index = i.toUInt64 ∧
        -- Its cells are cell `i` of each row, in row order.
        sidecars[i].column.data.toList.map some = rows.map (·.1[i]?) ∧
        -- Its proofs are proof `i` of each row, in row order.
        sidecars[i].kzgProofs.data.toList.map some = rows.map (·.2[i]?) ∧
        -- Every entry carries the given header, commitments, branch, slot and root.
        sidecars[i].kzgCommitments = commitments ∧
        sidecars[i].signedBlockHeader = header ∧
        sidecars[i].kzgCommitmentsInclusionProof = branch ∧
        sidecars[i].slot = slot ∧
        sidecars[i].beaconBlockRoot = root := by
  constructor
  · intro built
    obtain ⟨lengths, entries⟩ := getDataColumnSidecars_spec built
    refine ⟨fun before => getDataColumnSidecars_length_of_lt_glamsterdam before built,
      fun filled columns => ?_, lengths, entries⟩
    -- The last column reaches every row, and its cells fit in a sidecar.
    have last : preset.NUMBER_OF_COLUMNS.toNat - 1 < sidecars.length := by
      simp only [lengths, filled, ↓reduceIte]
      omega
    obtain ⟨-, cells, proofs, -⟩ := entries _ last
    refine ⟨fun row member => ⟨?_, ?_⟩, ?_⟩
    · have found : row.1[preset.NUMBER_OF_COLUMNS.toNat - 1]? ∈
          (sidecars[preset.NUMBER_OF_COLUMNS.toNat - 1]'last).column.data.toList.map some := by
        rw [cells]
        exact List.mem_map_of_mem member
      obtain ⟨_, -, same⟩ := List.mem_map.mp found
      have := (Array.getElem?_eq_some_iff.mp same.symm).1
      omega
    · have found : row.2[preset.NUMBER_OF_COLUMNS.toNat - 1]? ∈
          (sidecars[preset.NUMBER_OF_COLUMNS.toNat - 1]'last).kzgProofs.data.toList.map some := by
        rw [proofs]
        exact List.mem_map_of_mem member
      obtain ⟨_, -, same⟩ := List.mem_map.mp found
      have := (Array.getElem?_eq_some_iff.mp same.symm).1
      omega
    · have size := congrArg List.length cells
      simp only [List.length_map, Array.length_toList] at size
      exact size ▸ (sidecars[preset.NUMBER_OF_COLUMNS.toNat - 1]'last).column.size_le_limit
  · rintro ⟨counted, full, lengths, entries⟩
    -- The build succeeds, and its sidecars have the same shape.
    obtain ⟨made, built⟩ : ∃ made,
        getDataColumnSidecars preset header commitments branch root slot rows = .ok made := by
      by_cases empty : rows = []
      · exact getDataColumnSidecars_exists_ok (by simp [empty]) counted (by simp [empty])
      by_cases none : preset.NUMBER_OF_COLUMNS.toNat = 0
      · unfold getDataColumnSidecars
        by_cases before : fork < .glamsterdam
        · simp [before, counted before, empty, none, pure, Except.pure, bind, Except.bind]
        · simp [before, empty, none, pure, Except.pure, bind, Except.bind]
      obtain ⟨fits, bounded⟩ := full empty none
      exact getDataColumnSidecars_exists_ok fits counted fun _ => bounded
    rw [built]
    obtain ⟨madeLengths, madeEntries⟩ := getDataColumnSidecars_spec built
    congr 1
    refine List.ext_getElem (madeLengths.trans lengths.symm) fun i inMade inside => ?_
    obtain ⟨index, cells, proofs, c, h, b, s, r⟩ := madeEntries i inMade
    obtain ⟨index', cells', proofs', c', h', b', s', r'⟩ := entries i inside
    exact sidecar_eq (index.trans index'.symm) (array_eq_of_map_some (cells.trans cells'.symm))
      (c.trans c'.symm) (array_eq_of_map_some (proofs.trans proofs'.symm)) (h.trans h'.symm)
      (b.trans b'.symm) (s.trans s'.symm) (r.trans r'.symm)

open Cryptography.Kzg in
/-- The sidecars of a block rebuilt from one of its sidecars, in full. -/
theorem getDataColumnSidecarsFromColumnSidecar_eq_ok_iff {preset : Preset} {fork : Fork}
    -- A sidecar, the cells and proofs of each blob, one row per blob, and a list of sidecars.
    {sidecar : DataColumnSidecar preset fork} {rows : List (Array Cell × Array KZGProof)}
    {sidecars : List (DataColumnSidecar preset fork)} :
    -- The rebuild from what the sidecar carries gives these exactly when the facts below hold.
    getDataColumnSidecarsFromColumnSidecar sidecar rows = .ok sidecars ↔
      -- Before Gloas, there must be one row per commitment.
      (∀ beforeGloas : fork < .glamsterdam,
        rows.length = (sidecar.kzgCommitments beforeGloas).data.size) ∧
      -- When there is a row and a column, two conditions hold.
      (rows ≠ [] → preset.NUMBER_OF_COLUMNS.toNat ≠ 0 →
        -- Each row must reach every column, with a cell and a proof.
        (∀ row ∈ rows, preset.NUMBER_OF_COLUMNS.toNat ≤ row.1.size ∧
          preset.NUMBER_OF_COLUMNS.toNat ≤ row.2.size) ∧
        -- The rows must fit in a sidecar.
        rows.length ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) ∧
      -- The sidecars then number one per column, or none with no row.
      sidecars.length = (if rows = [] then 0 else preset.NUMBER_OF_COLUMNS.toNat) ∧
      -- Entry `i` holds column `i`.
      ∀ (i : Nat) (inside : i < sidecars.length),
        -- Entry `i` has index `i`.
        sidecars[i].index = i.toUInt64 ∧
        -- Its cells are cell `i` of each row, in row order.
        sidecars[i].column.data.toList.map some = rows.map (·.1[i]?) ∧
        -- Its proofs are proof `i` of each row, in row order.
        sidecars[i].kzgProofs.data.toList.map some = rows.map (·.2[i]?) ∧
        -- Every entry carries the header, commitments and branch of the sidecar before Gloas.
        sidecars[i].kzgCommitments = sidecar.kzgCommitments ∧
        sidecars[i].signedBlockHeader = sidecar.signedBlockHeader ∧
        sidecars[i].kzgCommitmentsInclusionProof = sidecar.kzgCommitmentsInclusionProof ∧
        -- Every entry carries the slot and root of the sidecar from Gloas.
        sidecars[i].slot = sidecar.slot ∧
        sidecars[i].beaconBlockRoot = sidecar.beaconBlockRoot :=
  getDataColumnSidecars_eq_ok_iff

/-- Byte `i` of the versioned hash of a commitment.

It is the version of KZG at byte zero, and byte `i` of the SHA-256 hash of the commitment after.

The Deneb beacon chain specification gives this hash, §Helpers, Misc. -/
theorem getElem_commitmentVersionedHash (commitment : Cryptography.Kzg.KZGCommitment) {i : Nat}
    (inside : i < 32) :
    (commitmentVersionedHash commitment).bytes[i] =
      if i = 0 then Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG
      else (Cryptography.Hash.Sha256.hash32 (Base.bytesOfVector commitment.bytes))[i] := by
  unfold commitmentVersionedHash
  split
  · subst_vars
    exact Cryptography.Kzg.getElem_kzgCommitmentToVersionedHash_zero commitment
  · exact Cryptography.Kzg.getElem_kzgCommitmentToVersionedHash_of_ne_zero commitment inside ‹_›

end EthLib.Consensus
