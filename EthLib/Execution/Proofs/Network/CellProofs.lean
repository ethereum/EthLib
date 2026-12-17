module

public import EthLib.Base.Proofs.Bytes
public import EthLib.Base.Proofs.List
public import EthLib.Base.Proofs.MapM
public import EthLib.Cryptography.Proofs.Kzg.CellVerifier
public import EthLib.Execution.Network.CellProofs
public import EthLib.Execution.Proofs.Network.Cells
public import EthLib.Execution.Proofs.Transactions.Network
public import EthLib.Execution.Transactions.Network

/-!
# Proofs: the cell check of eth/72

The cell check places each cell as eth.md fixes, with the cell proof that EIP-7594 orders for it.

Once its counts and cell sizes hold, it passes exactly when the batch check of EIP-7594 passes.

`popcount` is the number of indices that the bitmap marks.

Each cell of a passing response then opens its commitment, or its batch challenge is a root.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Kzg (Bytes48 Cell TrustedSetup verifyCellKzgProofBatch)
open EthLib.Cryptography.Kzg.Constants (CELLS_PER_EXT_BLOB FIELD_ELEMENTS_PER_CELL)
open EthLib.Cryptography.Bls (G1 Fr)

/-! ## The constants -/

/-- A bitmap has one index for each cell of an extended blob. -/
theorem CELL_INDICES_eq_CELLS_PER_EXT_BLOB : CELL_INDICES = CELLS_PER_EXT_BLOB :=
  rfl

/-- The shape check and the cell check take one size of a cell. -/
theorem BYTES_PER_CELL_eq : BYTES_PER_CELL = Cryptography.Kzg.Constants.BYTES_PER_CELL :=
  rfl

/-- A bitmap marks as many indices as it counts. -/
theorem CellMask.length_indices (mask : CellMask) : mask.indices.length = mask.count :=
  rfl

/-- A bitmap marks only indices below 128. -/
theorem CellMask.lt_of_mem_indices {mask : CellMask} {j : Nat} (h : j ∈ mask.indices) :
    j < CELLS_PER_EXT_BLOB := by
  unfold CellMask.indices at h
  simpa [CELL_INDICES_eq_CELLS_PER_EXT_BLOB] using (List.mem_filter.mp h).1

/-! ## The layout of a group -/

/-- The marked places of a list of 128 items are the marked indices of the bitmap. -/
private theorem map_snd_filter_zipIdx_eq_indices {α : Type} (mask : CellMask) {l : List α}
    (hl : l.length = CELLS_PER_EXT_BLOB) :
    ((l.zipIdx.filter fun p => mask.has p.2).map (·.2)) = mask.indices := by
  have h := List.filter_map (f := Prod.snd) (p := mask.has) (l := l.zipIdx)
  rw [List.zipIdx_map_snd, hl, ← List.range_eq_range'] at h
  unfold CellMask.indices
  rw [CELL_INDICES_eq_CELLS_PER_EXT_BLOB, h]
  rfl

/-- The proofs of a blob are 128 items, when every blob has its 128 proofs. -/
private theorem length_blobProofs_eq {proofs : List Bytes48} {n b : Nat}
    (counted : proofs.length = CELLS_PER_EXT_BLOB * n) (hb : b < n) :
    ((proofs.drop (CELLS_PER_EXT_BLOB * b)).take CELLS_PER_EXT_BLOB).length =
      CELLS_PER_EXT_BLOB := by
  have : CELLS_PER_EXT_BLOB * b + CELLS_PER_EXT_BLOB ≤ CELLS_PER_EXT_BLOB * n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hb
  simp only [List.length_take, List.length_drop]
  omega

/-- The marked proofs of a blob are as many as the marked indices. -/
private theorem length_markedProofs_eq_count {mask : CellMask} {commitments proofs : List Bytes48}
    (counted : proofs.length = CELLS_PER_EXT_BLOB * commitments.length)
    {p : Bytes48 × Nat} (hp : p ∈ commitments.zipIdx) :
    ((((proofs.drop (CELLS_PER_EXT_BLOB * p.2)).take CELLS_PER_EXT_BLOB).zipIdx.filter
      (fun q => mask.has q.2)).map fun q => (p.1, q.2, q.1)).length = mask.count := by
  have hb : p.2 < commitments.length := by
    have := List.mem_zipIdx hp
    omega
  have := congrArg List.length
    (map_snd_filter_zipIdx_eq_indices mask (length_blobProofs_eq counted hb))
  simpa [CellMask.length_indices] using this

/-- With 128 proofs per commitment, a group has one opening per blob and per marked index. -/
theorem length_cellOpenings {mask : CellMask} {commitments proofs : List Bytes48}
    (counted : proofs.length = CELLS_PER_EXT_BLOB * commitments.length) :
    (cellOpenings mask commitments proofs).length = mask.count * commitments.length := by
  unfold cellOpenings
  rw [length_flatMap_eq_mul (k := mask.count), List.length_zipIdx]
  intro p hp
  exact length_markedProofs_eq_count counted hp

/-- With 128 proofs per commitment, opening `popcount * b + i` is commitment `b`.

Its index is the `i`-th marked index `j`, and its proof is proof `128 b + j`. -/
theorem getElem?_cellOpenings {mask : CellMask} {commitments proofs : List Bytes48}
    {b i j : Nat} {commitment proof : Bytes48}
    (counted : proofs.length = CELLS_PER_EXT_BLOB * commitments.length)
    (hc : commitments[b]? = some commitment) (hj : mask.indices[i]? = some j)
    (hp : proofs[CELLS_PER_EXT_BLOB * b + j]? = some proof) :
    (cellOpenings mask commitments proofs)[mask.count * b + i]? = some (commitment, j, proof) := by
  have hbn : b < commitments.length := (List.getElem?_eq_some_iff.mp hc).1
  have hmap := map_snd_filter_zipIdx_eq_indices mask (length_blobProofs_eq counted hbn)
  have hi : i < mask.count := (List.getElem?_eq_some_iff.mp hj).1
  have hj128 : j < CELLS_PER_EXT_BLOB := CellMask.lt_of_mem_indices (List.mem_of_getElem? hj)
  unfold cellOpenings
  rw [getElem?_flatMap_mul_add hi (fun p hp => length_markedProofs_eq_count counted hp),
    List.getElem?_zipIdx, hc]
  simp only [Option.map_some, Option.bind_some, Nat.zero_add]
  -- The `i`-th kept proof of blob `b` is at place `j`, so it is proof `128 b + j`.
  have hk : (((proofs.drop (CELLS_PER_EXT_BLOB * b)).take CELLS_PER_EXT_BLOB).zipIdx.filter
      (fun q => mask.has q.2))[i]? = some (proof, j) := by
    have h1 := congrArg (·[i]?) hmap
    simp only [List.getElem?_map] at h1
    rw [hj] at h1
    obtain ⟨e, he, hej⟩ := Option.map_eq_some_iff.mp h1
    have hmem := List.mem_of_getElem? he
    have := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hmem).1
    rw [he]
    simp only [hej] at this
    rw [List.getElem?_take_of_lt hj128, List.getElem?_drop, hp] at this
    have : e.1 = proof := by simpa using this.symm
    exact congrArg some (Prod.ext this hej)
  simp [hk]

/-! ## A full bitmap -/

/-- A bitmap that counts 128 indices marks each index below 128. -/
theorem CellMask.indices_of_count_eq {mask : CellMask} (full : mask.count = CELLS_PER_EXT_BLOB) :
    mask.indices = List.range CELLS_PER_EXT_BLOB := by
  unfold CellMask.indices
  rw [CELL_INDICES_eq_CELLS_PER_EXT_BLOB, List.filter_eq_self, ← List.length_filter_eq_length_iff,
    List.length_range]
  exact full

/-- Two lists of `k n` items are equal when they agree at each place `k b + j`, for `j < k`. -/
private theorem eq_of_getElem?_mul_add {α : Type} {k n : Nat} {l l' : List α}
    (hl : l.length = k * n) (hl' : l'.length = k * n)
    (h : ∀ b < n, ∀ j < k, l[k * b + j]? = l'[k * b + j]?) : l = l' := by
  apply List.ext_getElem?
  intro m
  by_cases hm : m < k * n
  · have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by simp [hk] at hm
    have hb : m / k < n := (Nat.div_lt_iff_lt_mul hk).mpr (by rwa [Nat.mul_comm] at hm)
    have := h (m / k) hb (m % k) (Nat.mod_lt m hk)
    rwa [Nat.div_add_mod] at this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- With every index marked, the openings are those of the batch check of whole blobs. -/
theorem cellOpenings_of_count_eq {mask : CellMask} {commitments proofs : List Bytes48}
    -- The bitmap marks all 128 indices.
    (full : mask.count = CELLS_PER_EXT_BLOB)
    -- There are 128 cell proofs for each commitment.
    (counted : proofs.length = CELLS_PER_EXT_BLOB * commitments.length) :
    -- Commitment `b` comes 128 times in a row, once for each cell of blob `b`.
    ((cellOpenings mask commitments proofs).map (·.1)).toArray =
        commitments.toArray.flatMap (fun c => Array.replicate CELLS_PER_EXT_BLOB c) ∧
      -- The cell indices run from 0 to 127, once for each blob.
      ((cellOpenings mask commitments proofs).map (·.2.1)).toArray =
        (Array.replicate commitments.length (List.range CELLS_PER_EXT_BLOB).toArray).flatten ∧
      -- The cell proofs are those of the transaction, in their order.
      ((cellOpenings mask commitments proofs).map (·.2.2)).toArray = proofs.toArray := by
  have hlen := length_cellOpenings (mask := mask) counted
  rw [full] at hlen
  have hind := CellMask.indices_of_count_eq full
  -- Each place `128 b + j` holds commitment `b`, index `j` and proof `128 b + j`.
  have at_place : ∀ b < commitments.length, ∀ j < CELLS_PER_EXT_BLOB,
      ∃ c p, commitments[b]? = some c ∧ proofs[CELLS_PER_EXT_BLOB * b + j]? = some p ∧
        (cellOpenings mask commitments proofs)[CELLS_PER_EXT_BLOB * b + j]? = some (c, j, p) := by
    intro b hb j hj
    have hp : CELLS_PER_EXT_BLOB * b + j < proofs.length := by
      rw [counted]
      calc CELLS_PER_EXT_BLOB * b + j < CELLS_PER_EXT_BLOB * b + CELLS_PER_EXT_BLOB := by omega
        _ = CELLS_PER_EXT_BLOB * (b + 1) := by rw [Nat.mul_succ]
        _ ≤ CELLS_PER_EXT_BLOB * commitments.length := Nat.mul_le_mul_left _ hb
    refine ⟨commitments[b], proofs[CELLS_PER_EXT_BLOB * b + j], by simp [hb], by simp [hp], ?_⟩
    have := getElem?_cellOpenings (mask := mask) (i := j) counted
      (List.getElem?_eq_getElem hb) (by simp [hind, hj]) (List.getElem?_eq_getElem hp)
    rwa [full] at this
  refine ⟨?_, ?_, ?_⟩
  · apply Array.toList_inj.mp
    simp only [Array.toList_flatMap, Array.toList_replicate]
    refine eq_of_getElem?_mul_add (k := CELLS_PER_EXT_BLOB) (n := commitments.length)
      (by simp [hlen]) ?_ fun b hb j hj => ?_
    · rw [length_flatMap_eq_mul (k := CELLS_PER_EXT_BLOB) (by simp)]
    · obtain ⟨c, p, hc, -, ho⟩ := at_place b hb j hj
      rw [getElem?_flatMap_mul_add hj (by simp), List.getElem?_map, ho, hc]
      simp [hj]
  · apply Array.toList_inj.mp
    simp only [Array.toList_flatten, Array.toList_replicate, List.map_replicate]
    rw [← List.flatMap_id]
    refine eq_of_getElem?_mul_add (k := CELLS_PER_EXT_BLOB) (n := commitments.length)
      (by simp [hlen]) ?_ fun b hb j hj => ?_
    · rw [length_flatMap_eq_mul (k := CELLS_PER_EXT_BLOB) (by simp [List.mem_replicate])]
      simp
    · obtain ⟨c, p, -, -, ho⟩ := at_place b hb j hj
      rw [getElem?_flatMap_mul_add (k := CELLS_PER_EXT_BLOB) hj (by simp [List.mem_replicate]),
        List.getElem?_map, ho]
      simp [hb, hj]
  · apply Array.toList_inj.mp
    refine eq_of_getElem?_mul_add (by simp [hlen]) counted fun b hb j hj => ?_
    obtain ⟨c, p, -, hp, ho⟩ := at_place b hb j hj
    rw [List.getElem?_map, ho, hp]
    rfl

/-- From Fusaka, the check of whole blobs is the batch check on the layout of a full bitmap. -/
theorem verifyBlobBundle_eq_of_count_eq {setup : TrustedSetup} {fork : Fork} {mask : CellMask}
    {blobs : List Cryptography.Kzg.Blob} {commitments : List Cryptography.Kzg.KZGCommitment}
    {proofs : List Cryptography.Kzg.KZGProof}
    -- The fork is Fusaka or later, where the check of whole blobs checks their cells.
    (fusaka : fork ≥ .fusaka)
    -- The bitmap marks all 128 indices.
    (full : mask.count = CELLS_PER_EXT_BLOB)
    -- There are as many blobs as commitments.
    (blobsCounted : blobs.length = commitments.length)
    -- There are 128 cell proofs for each commitment.
    (counted : proofs.length = CELLS_PER_EXT_BLOB * commitments.length) :
    -- The check of whole blobs computes the cells of each blob and checks them on the layout.
    Transactions.verifyBlobBundle setup fork blobs commitments proofs =
      let openings := cellOpenings mask (commitments.map (·.bytes)) (proofs.map (·.bytes))
      blobs.mapM Cryptography.Kzg.computeCells >>= fun cells =>
        verifyCellKzgProofBatch setup (openings.map (·.1)).toArray (openings.map (·.2.1)).toArray
          cells.toArray.flatten (openings.map (·.2.2)).toArray := by
  obtain ⟨h1, h2, h3⟩ := cellOpenings_of_count_eq (mask := mask) full
    (commitments := commitments.map (·.bytes)) (proofs := proofs.map (·.bytes))
    (by simpa using counted)
  unfold Transactions.verifyBlobBundle
  rw [ite_eq_left fusaka]
  simp only [h1, h2, h3, List.length_map, blobsCounted]
  simp [List.flatMap_map]

/-- The bitmap of 16 bytes `0xff` marks all 128 indices. -/
theorem CellMask.count_replicate_ff :
    CellMask.count (Vector.replicate 16 0xFF) = CELLS_PER_EXT_BLOB := by
  decide +kernel

/-- From Fusaka, the check of whole blobs is the batch check on the layout of the bitmap `0xff…`. -/
theorem verifyBlobBundle_eq_of_full {setup : TrustedSetup} {fork : Fork}
    {blobs : List Cryptography.Kzg.Blob} {commitments : List Cryptography.Kzg.KZGCommitment}
    {proofs : List Cryptography.Kzg.KZGProof}
    -- The fork is Fusaka or later, where the check of whole blobs checks their cells.
    (fusaka : fork ≥ .fusaka)
    -- There are as many blobs as commitments.
    (blobsCounted : blobs.length = commitments.length)
    -- There are 128 cell proofs for each commitment.
    (counted : proofs.length = CELLS_PER_EXT_BLOB * commitments.length) :
    -- The check of whole blobs computes the cells of each blob and checks them on the layout.
    Transactions.verifyBlobBundle setup fork blobs commitments proofs =
      let openings := cellOpenings (Vector.replicate 16 0xFF) (commitments.map (·.bytes))
        (proofs.map (·.bytes))
      blobs.mapM Cryptography.Kzg.computeCells >>= fun cells =>
        verifyCellKzgProofBatch setup (openings.map (·.1)).toArray (openings.map (·.2.1)).toArray
          cells.toArray.flatten (openings.map (·.2.2)).toArray :=
  verifyBlobBundle_eq_of_count_eq fusaka CellMask.count_replicate_ff blobsCounted counted

/-! ## The check of a group -/

/-- The size check of the cells of a group passes exactly when the cells are its arrays. -/
private theorem mapM_exactBytes_eq_ok_iff {ε : Type} {n : Nat} {bad : Nat → ε}
    {group : List ByteArray} {cells : List (Vector UInt8 n)} :
    group.mapM (fun cell => exactBytes n cell bad) = .ok cells ↔
      cells.map (·.toArray) = group.map (·.data) := by
  rw [mapM_eq_ok_iff]
  constructor
  · rintro ⟨hlen, H⟩
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simpa using (exactBytes_eq_ok_iff.mp (H i (by simpa using h2)))
  · intro h
    have hlen : cells.length = group.length := by simpa using congrArg List.length h
    refine ⟨hlen, fun i hi => exactBytes_eq_ok_iff.mpr ?_⟩
    have hc := congrArg (·[i]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hlen ▸ hi)] at hc
    simpa using hc

/-- The check of a group gives a verdict exactly when the batch check on its layout gives it. -/
theorem verifyCellGroup_eq_ok_iff {setup : TrustedSetup} {mask : CellMask}
    {index : Nat} {group : List ByteArray} {commitments proofs : List Bytes48} {result : Bool} :
    -- The check of the group gives the verdict `result`.
    verifyCellGroup setup mask index group commitments proofs = .ok result ↔
      -- There are 128 cell proofs for each commitment.
      proofs.length = CELLS_PER_EXT_BLOB * commitments.length ∧
      -- There is one cell for each blob and each marked index.
      group.length = mask.count * commitments.length ∧
      -- Each cell is 2048 bytes, and the batch check on the layout gives `result`.
      ∃ cells : List Cell, cells.map (·.toArray) = group.map (·.data) ∧
        verifyCellKzgProofBatch setup
          ((cellOpenings mask commitments proofs).map (·.1)).toArray
          ((cellOpenings mask commitments proofs).map (·.2.1)).toArray cells.toArray
          ((cellOpenings mask commitments proofs).map (·.2.2)).toArray = .ok result := by
  unfold verifyCellGroup
  by_cases hp : proofs.length = CELLS_PER_EXT_BLOB * commitments.length
  · have hl := length_cellOpenings (mask := mask) hp
    by_cases hg : group.length = mask.count * commitments.length
    · simp only [hp, hg, hl, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
      cases hm : group.mapM (fun cell => exactBytes Cryptography.Kzg.Constants.BYTES_PER_CELL
          cell fun size => CellProofError.shape (.cellSize size)) with
      | error e =>
        simp only [bind, Except.bind, reduceCtorEq, false_iff, not_exists]
        intro cells hcells
        have := (mapM_exactBytes_eq_ok_iff
          (bad := fun size => CellProofError.shape (.cellSize size))).mpr hcells.1
        rw [hm] at this
        cases this
      | ok cs =>
        have hcs := mapM_exactBytes_eq_ok_iff.mp hm
        simp only [bind, Except.bind, mapError_ok_iff]
        constructor
        · intro h
          exact ⟨cs, hcs, h⟩
        · rintro ⟨cells, hcells, h⟩
          have : cells = cs :=
            (List.map_inj_right fun a b hab => Vector.toArray_inj.mp hab).mp
              (hcells.trans hcs.symm)
          rw [← this]
          exact h
    · have hg' : ¬ group.length = (cellOpenings mask commitments proofs).length := by omega
      simp [hp, hg, hg', throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-! ## The check of a response -/

/-- A response passes the cell check exactly when each transaction has a group that passes. -/
theorem verifyCells_eq_ok_true_iff {setup : TrustedSetup} {mask : CellMask}
    {groups : List (List ByteArray)} {transactions : List (List Bytes48 × List Bytes48)} :
    verifyCells setup mask groups transactions = .ok true ↔
      ∃ same : groups.length = transactions.length, ∀ (i : Nat) (h : i < groups.length),
        verifyCellGroup setup mask i groups[i] transactions[i].1 transactions[i].2 = .ok true := by
  unfold verifyCells
  by_cases hlen : groups.length = transactions.length
  · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, exists_true_left]
    rw [allM_eq_ok_true_iff, List.forall_mem_iff_forall_getElem]
    simp only [List.length_zip, List.length_range, List.getElem_zip, List.getElem_range, hlen,
      Nat.min_self]
  · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-! ## The proof count of an elided network form -/

/-- With 128 cell proofs for each commitment, the check of a group never reports the proof count. -/
theorem verifyCellGroup_ne_proofCount {setup : TrustedSetup} {mask : CellMask} {index : Nat}
    {group : List ByteArray} {commitments proofs : List Bytes48} {index' expected actual : Nat}
    (counted : proofs.length = CELLS_PER_EXT_BLOB * commitments.length) :
    verifyCellGroup setup mask index group commitments proofs ≠
      .error (.proofCount index' expected actual) := by
  intro h
  unfold verifyCellGroup at h
  simp only [counted, ne_eq, not_true_eq_false, ↓reduceIte] at h
  by_cases hg : group.length = (cellOpenings mask commitments proofs).length
  · simp only [hg, not_true_eq_false, ↓reduceIte] at h
    cases hm : group.mapM (fun cell => exactBytes Cryptography.Kzg.Constants.BYTES_PER_CELL
        cell fun size => CellProofError.shape (.cellSize size)) with
    | error e =>
      -- A failing size check reports the size of a cell.
      obtain ⟨cell, -, hcell⟩ := exists_mem_of_mapM_error hm
      obtain ⟨-, rfl⟩ := exactBytes_eq_error_iff.mp hcell
      simp [hm, bind, Except.bind] at h
    | ok cs =>
      -- The batch check reports only its own errors.
      simp only [hm, bind, Except.bind] at h
      obtain ⟨e, -, he⟩ := mapError_eq_error_iff.mp h
      cases he
  · simp [hg, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- With 128 cell proofs for each commitment of each transaction, no proof count is reported. -/
theorem verifyCells_ne_proofCount {setup : TrustedSetup} {mask : CellMask}
    {groups : List (List ByteArray)} {transactions : List (List Bytes48 × List Bytes48)}
    {index expected actual : Nat}
    (counted : ∀ x ∈ transactions, x.2.length = CELLS_PER_EXT_BLOB * x.1.length) :
    verifyCells setup mask groups transactions ≠ .error (.proofCount index expected actual) := by
  intro h
  unfold verifyCells at h
  by_cases hlen : groups.length = transactions.length
  · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte] at h
    -- The failing group is one of the response, with the commitments and proofs of a transaction.
    obtain ⟨⟨i, group, commitments, proofs⟩, hmem, hgroup⟩ := allM_eq_error h
    have htx : (commitments, proofs) ∈ transactions :=
      List.of_mem_zip (List.of_mem_zip hmem).2 |>.2
    exact verifyCellGroup_ne_proofCount (counted _ htx) hgroup
  · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- An elided network form that passed its check has 128 cell proofs for each commitment. -/
theorem length_proofs_of_validateElided {w : Transactions.NetworkBlobTransaction}
    (h : Transactions.validateElided w = .ok ()) :
    (w.proofs.map (·.bytes)).length =
      CELLS_PER_EXT_BLOB * (w.commitments.map (·.bytes)).length := by
  obtain ⟨-, hc, hp, -⟩ := (Transactions.validateElided_eq_ok_iff w).mp h
  simp only [List.length_map, hp, hc, Transactions.proofCount]
  rfl

/-- On elided network forms that passed their check, the cell check reports no proof count. -/
theorem verifyCells_ne_proofCount_of_validateElided {setup : TrustedSetup} {mask : CellMask}
    {groups : List (List ByteArray)} {forms : List Transactions.NetworkBlobTransaction}
    {index expected actual : Nat}
    (h : ∀ w ∈ forms, Transactions.validateElided w = .ok ()) :
    verifyCells setup mask groups
        (forms.map fun w => (w.commitments.map (·.bytes), w.proofs.map (·.bytes))) ≠
      .error (.proofCount index expected actual) := by
  apply verifyCells_ne_proofCount
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact length_proofs_of_validateElided (h w hw)

/-! ## What a passing check gives -/

/-- Each opening of a group takes one of the commitments and one of the cell proofs. -/
theorem mem_of_mem_cellOpenings {mask : CellMask} {commitments proofs : List Bytes48}
    {o : Bytes48 × Nat × Bytes48} (h : o ∈ cellOpenings mask commitments proofs) :
    o.1 ∈ commitments ∧ o.2.2 ∈ proofs := by
  unfold cellOpenings at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨commitment, b⟩, hb, ⟨proof, j⟩, ⟨hpj, -⟩, rfl⟩ := h
  exact ⟨List.fst_mem_of_mem_zipIdx hb,
    List.mem_of_mem_drop (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hpj))⟩

/-- The inputs of the batch check of a group, with its cells read as cells of 2048 bytes. -/
def cellBatchInput (mask : CellMask) (commitments proofs : List Bytes48) (cells : List Cell) :
    Cryptography.Kzg.CellBatchInput where
  commitments := ((cellOpenings mask commitments proofs).map (·.1)).toArray
  cellIndices := ((cellOpenings mask commitments proofs).map (·.2.1)).toArray
  cells := cells.toArray
  proofs := ((cellOpenings mask commitments proofs).map (·.2.2)).toArray

/-- A passing response passed the batch check of each group, with each cell at its place. -/
theorem verifyCells_batch_of_eq_ok_true {setup : TrustedSetup} {mask : CellMask}
    {groups : List (List ByteArray)} {transactions : List (List Bytes48 × List Bytes48)}
    -- The response passes the cell check.
    (h : verifyCells setup mask groups transactions = .ok true)
    {t b i j : Nat} {group : List ByteArray} {commitments proofs : List Bytes48}
    {commitment proof : Bytes48}
    -- The response has the group `group` at place `t`.
    (hg : groups[t]? = some group)
    -- Transaction `t` has the commitments `commitments` and the cell proofs `proofs`.
    (ht : transactions[t]? = some (commitments, proofs))
    -- Blob `b` of the transaction has the commitment `commitment`.
    (hc : commitments[b]? = some commitment)
    -- The `i`-th index that the bitmap marks is `j`.
    (hj : mask.indices[i]? = some j)
    -- The cell proof of blob `b` at index `j` is `proof`.
    (hp : proofs[CELLS_PER_EXT_BLOB * b + j]? = some proof) :
    -- The group reads as cells of 2048 bytes, one of which is `cell`.
    ∃ (cells : List Cell) (cell : Cell),
      -- The cells `cells` are the arrays of the group.
      cells.map (·.toArray) = group.map (·.data) ∧
      -- The cell at place `popcount * b + i` is `cell`.
      cells[mask.count * b + i]? = some cell ∧
      -- The batch check of the group accepts.
      verifyCellKzgProofBatch setup (cellBatchInput mask commitments proofs cells).commitments
        (cellBatchInput mask commitments proofs cells).cellIndices
        (cellBatchInput mask commitments proofs cells).cells
        (cellBatchInput mask commitments proofs cells).proofs = .ok true ∧
      -- At that place the batch holds the commitment `commitment`.
      (cellBatchInput mask commitments proofs cells).commitments[mask.count * b + i]? =
        some commitment ∧
      -- At that place the batch holds the cell index `j`.
      (cellBatchInput mask commitments proofs cells).cellIndices[mask.count * b + i]? = some j ∧
      -- At that place the batch holds the cell proof `proof`.
      (cellBatchInput mask commitments proofs cells).proofs[mask.count * b + i]? = some proof := by
  obtain ⟨same, H⟩ := verifyCells_eq_ok_true_iff.mp h
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  have htx : transactions[t] = (commitments, proofs) := by
    simpa [List.getElem?_eq_getElem (same ▸ htl)] using ht
  have hgroup := H t htl
  rw [htx] at hgroup
  obtain ⟨counted, glen, cells, hcells, hbatch⟩ := verifyCellGroup_eq_ok_iff.mp hgroup
  have hb : b < commitments.length := (List.getElem?_eq_some_iff.mp hc).1
  have hi : i < mask.count := (List.getElem?_eq_some_iff.mp hj).1
  have hclen : cells.length = groups[t].length := by simpa using congrArg List.length hcells
  have hk : mask.count * b + i < cells.length := by
    rw [hclen, glen]
    calc mask.count * b + i < mask.count * b + mask.count := by omega
      _ = mask.count * (b + 1) := by rw [Nat.mul_succ]
      _ ≤ mask.count * commitments.length := Nat.mul_le_mul_left _ hb
  have ho := getElem?_cellOpenings counted hc hj hp
  refine ⟨cells, cells[mask.count * b + i], hcells, List.getElem?_eq_getElem hk, hbatch,
    ?_, ?_, ?_⟩ <;>
    simp [cellBatchInput, List.getElem?_map, ho]

/-- A passing response has each cell valid for its commitment, or a challenge that is a root. -/
theorem verifyCells_valid_or_root {setup : TrustedSetup} {τ : Fr}
    -- The setup is well formed, with the secret `τ`.
    (hs : setup.WellFormed τ)
    {c w : Bytes48 → Fr} {mask : CellMask} {groups : List (List ByteArray)}
    {transactions : List (List Bytes48 × List Bytes48)}
    -- The response passes the cell check.
    (h : verifyCells setup mask groups transactions = .ok true)
    {t b i j : Nat} {group : List ByteArray} {commitments proofs : List Bytes48}
    {commitment proof : Bytes48}
    -- The response has the group `group` at place `t`.
    (hg : groups[t]? = some group)
    -- Transaction `t` has the commitments `commitments` and the cell proofs `proofs`.
    (ht : transactions[t]? = some (commitments, proofs))
    -- Each commitment that decodes gives a point that represents its scalar `c x`.
    (hC : ∀ x ∈ commitments, ∀ P, Cryptography.Kzg.uncompressG1 x = .ok P →
      G1.Represents P (c x))
    -- Each cell proof that decodes gives a point that represents its scalar `w x`.
    (hP : ∀ x ∈ proofs, ∀ P, Cryptography.Kzg.uncompressG1 x = .ok P →
      G1.Represents P (w x))
    -- Blob `b` of the transaction has the commitment `commitment`.
    (hc : commitments[b]? = some commitment)
    -- The `i`-th index that the bitmap marks is `j`.
    (hj : mask.indices[i]? = some j)
    -- The cell proof of blob `b` at index `j` is `proof`.
    (hp : proofs[CELLS_PER_EXT_BLOB * b + j]? = some proof) :
    -- The group reads as cells of 2048 bytes, one of which is `cell`, with the values `evals`.
    ∃ (cells : List Cell) (cell : Cell) (evals : Cryptography.Kzg.CosetEvals),
      -- The cells `cells` are the arrays of the group.
      cells.map (·.toArray) = group.map (·.data) ∧
      -- The cell at place `popcount * b + i` is `cell`.
      cells[mask.count * b + i]? = some cell ∧
      -- The cell decodes to the values `evals`.
      Cryptography.Kzg.cellToCosetEvals cell = .ok evals ∧
      -- The cell opens the commitment at index `j` with the proof.
      (c commitment - (Cryptography.Kzg.cellInterpolant j evals).eval τ =
          w proof * (τ ^ FIELD_ELEMENTS_PER_CELL -
            Cryptography.Kzg.cellShift j ^ FIELD_ELEMENTS_PER_CELL) ∨
        -- Otherwise some cell of the group does not open: the error polynomial is not zero.
        ((cellBatchInput mask commitments proofs cells).toCellBatch.errorPoly τ c w ≠ 0 ∧
          -- The challenge of the group is a root of that polynomial.
          ((cellBatchInput mask commitments proofs cells).toCellBatch.errorPoly τ c w).eval
            (cellBatchInput mask commitments proofs cells).toCellBatch.challenge = 0)) := by
  obtain ⟨cells, cell, hcells, hcell, hbatch, hyc, hyj, hyp⟩ :=
    verifyCells_batch_of_eq_ok_true h hg ht hc hj hp
  have hycell : (cellBatchInput mask commitments proofs cells).cells[mask.count * b + i]? =
      some cell := by
    simpa [cellBatchInput] using hcell
  -- The batch decoded its cells, and the decoding of the cell at place `k` is `evals[k]`.
  obtain ⟨-, -, -, -, evals, hev, -⟩ := Cryptography.Kzg.verifyCellKzgProofBatch_eq_ok hbatch
  have hx := Cryptography.Kzg.decodeCells_of_ok hev
  obtain ⟨hesz, hek⟩ := array_mapM_ok hev
  obtain ⟨hk, hck⟩ := Array.getElem?_eq_some_iff.mp hycell
  have hdec := hek _ hk (by omega)
  rw [hck] at hdec
  refine ⟨cells, cell, evals[mask.count * b + i], hcells, hcell, hdec, ?_⟩
  -- Every commitment and every proof of the batch is one of the transaction.
  have memC : ∀ x ∈ (cellBatchInput mask commitments proofs cells).commitments,
      x ∈ commitments := by
    intro x hx
    simp only [cellBatchInput, List.mem_toArray, List.mem_map] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    exact (mem_of_mem_cellOpenings ho).1
  have memP : ∀ x ∈ (cellBatchInput mask commitments proofs cells).proofs, x ∈ proofs := by
    intro x hx
    simp only [cellBatchInput, List.mem_toArray, List.mem_map] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    exact (mem_of_mem_cellOpenings ho).2
  rcases Cryptography.Kzg.verifyCellKzgProofBatch_valid_or_root hs
      (cellBatchInput mask commitments proofs cells)
      (fun k hk P hP' => hC _ (memC _ (by
        rw [getElem!_pos (cellBatchInput mask commitments proofs cells).commitments k hk]
        exact Array.getElem_mem hk)) P hP')
      (fun k hk P hP' => hP _ (memP _ (by
        rw [getElem!_pos (cellBatchInput mask commitments proofs cells).proofs k hk]
        exact Array.getElem_mem hk)) P hP')
      hbatch with hall | hroot
  · left
    have := hall _ hk
    obtain ⟨hkc, hc'⟩ := Array.getElem?_eq_some_iff.mp hyc
    obtain ⟨hkj, hj'⟩ := Array.getElem?_eq_some_iff.mp hyj
    obtain ⟨hkp, hp'⟩ := Array.getElem?_eq_some_iff.mp hyp
    have hx' : (cellBatchInput mask commitments proofs cells).toCellBatch.cosetsEvals = evals := hx
    rw [getElem!_pos (cellBatchInput mask commitments proofs cells).commitments _ hkc,
      getElem!_pos (cellBatchInput mask commitments proofs cells).cellIndices _ hkj,
      getElem!_pos (cellBatchInput mask commitments proofs cells).proofs _ hkp, hc', hj', hp', hx',
      getElem!_pos evals _ (by omega)] at this
    exact this
  · exact Or.inr hroot

/-- Two errors with one code come from one constructor. -/
theorem CellProofError.code_injective (e₁ e₂ : CellProofError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  cases e₁ with
  | shape s₁ =>
    cases e₂ with
    | shape => rfl
    | proofCount => cases s₁ <;> simp [CellProofError.code, CellsError.code] at h
    | kzg => cases s₁ <;> simp [CellProofError.code, CellsError.code] at h
  | proofCount =>
    cases e₂ with
    | shape s₂ => cases s₂ <;> simp [CellProofError.code, CellsError.code] at h
    | proofCount => rfl
    | kzg => simp [CellProofError.code] at h
  | kzg =>
    cases e₂ with
    | shape s₂ => cases s₂ <;> simp [CellProofError.code, CellsError.code] at h
    | proofCount => simp [CellProofError.code] at h
    | kzg => rfl

/-- Two shape errors with one code come from one constructor of the shape errors. -/
theorem CellProofError.shape_code_injective (s₁ s₂ : CellsError)
    (h : (CellProofError.shape s₁).code = (CellProofError.shape s₂).code) :
    s₁.ctorIdx = s₂.ctorIdx :=
  CellsError.code_injective s₁ s₂ h

end EthLib.Execution.Network
