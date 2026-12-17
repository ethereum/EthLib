module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Network.Cells
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the cells of eth/72

A response of cells passes the check exactly when it keeps the rules of a Cells answer.

A bitmap of cell indices marks each index by one bit of its 16 bytes.

A subset of a bitmap counts no more indices than the bitmap that holds it.

A subset that counts at least as many indices is the bitmap itself.

The cell check reads each cell at the commitment, index and proof that the layout of eth.md gives.

It passes exactly when the batch check of EIP-7594 passes on them.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base

/-- Bit `j < 8` of a byte, read by a shift and a mask of 1, is bit `j` of its number. -/
private theorem shift_and_one (x : UInt8) {j : Nat} (hj : j < 8) :
    ((x >>> j.toUInt8) &&& 1 == 1) = x.toNat.testBit j := by
  have bound : j < UInt8.size := by change j < 256; omega
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.toNat_and, UInt8.toNat_shiftRight,
    Nat.toUInt8_eq, UInt8.toNat_ofNat_of_lt' bound, Nat.mod_eq_of_lt hj, UInt8.toNat_one,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

/-- A bitmap marks index `i` exactly when `i < 128` and bit `i % 8` of byte `i / 8` is set. -/
theorem CellMask.has_eq_true_iff {mask : CellMask} {i : Nat} :
    -- Bits count from the least significant bit, as a little-endian 128-bit number reads.
    mask.has i = true ↔ ∃ h : i < 128, (mask[i / 8]'(by omega)).toNat.testBit (i % 8) = true := by
  unfold CellMask.has
  by_cases h : i < 128
  · have h' : i / 8 < 16 := by omega
    simp only [h', ↓reduceDIte, shift_and_one _ (Nat.mod_lt i (by decide) : i % 8 < 8), h,
      exists_true_left]
  · have h' : ¬ i / 8 < 16 := by omega
    simp [h, h']

/-- A bitmap marks no index from 128 on. -/
private theorem CellMask.has_of_le {mask : CellMask} {i : Nat} (h : 128 ≤ i) :
    mask.has i = false := by
  cases hm : mask.has i
  · rfl
  · obtain ⟨hi, _⟩ := CellMask.has_eq_true_iff.mp hm
    omega

/-- A bitmap is a subset of another exactly when the other marks each index that it marks. -/
theorem CellMask.subset_eq_true_iff {a b : CellMask} :
    a.subset b = true ↔ ∀ i, a.has i = true → b.has i = true := by
  simp only [CellMask.subset, CELL_INDICES, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro H i hi
    by_cases hlt : i < 128
    · rcases H i hlt with h | h
      · simp [h] at hi
      · exact h
    · simp [CellMask.has_of_le (Nat.le_of_not_lt hlt)] at hi
  · intro H i _
    cases hi : a.has i
    · exact Or.inl rfl
    · exact Or.inr (H i hi)

/-- Every bitmap is a subset of itself. -/
theorem CellMask.subset_refl (mask : CellMask) : mask.subset mask = true :=
  CellMask.subset_eq_true_iff.mpr fun _ h => h

/-- The subset relation on bitmaps is transitive. -/
theorem CellMask.subset_trans {a b c : CellMask} (hab : a.subset b = true)
    (hbc : b.subset c = true) : a.subset c = true :=
  CellMask.subset_eq_true_iff.mpr fun i hi =>
    CellMask.subset_eq_true_iff.mp hbc i (CellMask.subset_eq_true_iff.mp hab i hi)

/-- The count of a bitmap is the sum, over its 16 bytes, of the number of set bits of each. -/
theorem CellMask.count_eq_sum {mask : CellMask} :
    mask.count =
      (mask.toList.map fun x => (List.range 8).countP fun j => x.toNat.testBit j).sum := by
  have hr : List.range 128 =
      (List.range 16).flatMap (fun k => (List.range 8).map (8 * k + ·)) := by
    decide
  unfold CellMask.count CellMask.indices
  rw [CELL_INDICES, hr, ← List.countP_eq_length_filter, List.countP_flatMap]
  congr 1
  apply List.ext_getElem (by simp)
  intro k h1 _
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList, Function.comp_apply,
    List.countP_map]
  apply List.countP_congr
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  have hdiv : (8 * k + j) / 8 = k := by omega
  have hmod : (8 * k + j) % 8 = j := by omega
  simp only [Function.comp_apply]
  rw [CellMask.has_eq_true_iff]
  simp only [hdiv, hmod]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩

/-- A subset counts no more indices than the bitmap that holds it. -/
theorem CellMask.count_le_count_of_subset {a b : CellMask} (h : a.subset b = true) :
    a.count ≤ b.count := by
  unfold CellMask.count CellMask.indices
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun i _ hi => CellMask.subset_eq_true_iff.mp h i hi

/-- Two bitmaps that agree on every index below 128 are equal. -/
theorem CellMask.ext_has {a b : CellMask} (h : ∀ i < CELL_INDICES, a.has i = b.has i) :
    a = b := by
  apply Vector.ext
  intro k hk
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  -- Bit `j` of byte `k` has cell index `8 * k + j`.
  have := h (8 * k + j) (by unfold CELL_INDICES; omega)
  simp only [CellMask.has, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega,
    hk, ↓reduceDIte, shift_and_one _ hj] at this
  simpa only [BitVec.getElem_eq_testBit_toNat, UInt8.toNat_toBitVec] using this

/-- A subset that counts at least as many indices as its containing bitmap equals that bitmap. -/
theorem CellMask.eq_of_subset_of_count_le {a b : CellMask} (hsub : a.subset b = true)
    (hcount : b.count ≤ a.count) : a = b := by
  -- Filtering the indices marked by `a` through `b` keeps every index.
  have hfilter : ((List.range CELL_INDICES).filter a.has).filter b.has =
      (List.range CELL_INDICES).filter a.has :=
    List.filter_eq_self.mpr fun i hi =>
      CellMask.subset_eq_true_iff.mp hsub i (List.mem_filter.mp hi).2
  have hsublist := (List.filter_sublist (p := a.has) (l := List.range CELL_INDICES)).filter b.has
  rw [hfilter] at hsublist
  have hindices := hsublist.eq_of_length_le hcount
  refine CellMask.ext_has fun i hi => ?_
  have hmem : i ∈ (List.range CELL_INDICES).filter a.has ↔
      i ∈ (List.range CELL_INDICES).filter b.has := by rw [hindices]
  apply Bool.eq_iff_iff.mpr
  simpa only [List.mem_filter, List.mem_range, hi, true_and] using hmem

/-- A bitmap marks at most 128 indices. -/
theorem CellMask.count_le (mask : CellMask) : mask.count ≤ 128 := by
  simpa only [CellMask.count, CellMask.indices, List.length_range, CELL_INDICES] using
    List.length_filter_le mask.has (List.range CELL_INDICES)

/-- The count is zero exactly when the bitmap marks no index. -/
theorem CellMask.count_eq_zero_iff {mask : CellMask} :
    mask.count = 0 ↔ ∀ i, mask.has i = false := by
  unfold CellMask.count CellMask.indices
  rw [← List.countP_eq_length_filter, List.countP_eq_zero]
  constructor
  · intro h i
    by_cases hi : i < 128
    · exact Bool.eq_false_iff.mpr (h i (List.mem_range.mpr hi))
    · exact CellMask.has_of_le (Nat.le_of_not_lt hi)
  · intro h i _ hi
    simp [h i] at hi

/-- A response passes the check exactly when it keeps every rule of a Cells answer. -/
theorem checkCells_eq_ok_iff {requested : List Hash32} {requestMask : CellMask}
    {blobs : List Nat} {hashes : List Hash32} {groups : List (List ByteArray)} {mask : CellMask} :
    checkCells requested requestMask blobs hashes groups mask = .ok () ↔
      -- It marks only indices that the request asks for.
      --
      -- It holds requested transactions, in the order of the request.
      --
      -- It has one group of cells for each transaction.
      mask.subset requestMask ∧ hashes.Sublist requested ∧ groups.length = hashes.length ∧
        -- It has one blob count for each transaction.
        blobs.length = hashes.length ∧
        ∀ (i : Nat) (hg : i < groups.length) (hb : i < blobs.length),
          -- Each group has one cell for each blob of its transaction and each marked index.
          groups[i].length = blobs[i] * mask.count ∧
            -- Each cell has 2048 bytes.
            ∀ cell ∈ groups[i], cell.size = BYTES_PER_CELL := by
  unfold checkCells
  by_cases hm : mask.subset requestMask
  · by_cases hs : hashes.isSublist requested
    · by_cases hg : groups.length = hashes.length
      · by_cases hb : blobs.length = hashes.length
        · simp only [hm, hs, hg, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ne_eq,
            not_true_eq_false, true_and, List.isSublist_iff_sublist.mp hs]
          simp only [bind_unit_ok_iff, pure, Except.pure, and_true]
          -- No step of either loop stops it early, so each loop passes when each step does.
          rw [forIn_unit_ok_iff (fun x => by
            split <;> simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] <;>
              (try split) <;> simp)]
          rw [List.forall_mem_iff_forall_getElem]
          simp only [List.length_zip, List.length_range, List.getElem_zip, List.getElem_range,
            hg, hb, Nat.min_self]
          refine forall_congr' fun i => ⟨fun H hgi _ => ?_, fun H hi => ?_⟩
          · have h1 := H (by omega)
            by_cases hA : groups[i].length = blobs[i] * mask.count
            · simp only [hA, not_true_eq_false, ↓reduceIte, bind_unit_ok_iff, true_and] at h1 ⊢
              rw [forIn_unit_ok_iff (fun cell => by
                split <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])] at h1
              intro cell hc
              have h2 := h1.1 cell hc
              by_cases hsz : cell.size = BYTES_PER_CELL
              · exact hsz
              · simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h2
            · simp [hA, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
          · obtain ⟨hA, hcells⟩ := H hi (by omega)
            simp only [hA, not_true_eq_false, ↓reduceIte, bind_unit_ok_iff, and_true]
            rw [forIn_unit_ok_iff (fun cell => by
              split <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])]
            intro cell hc
            simp [hcells cell hc]
        · simp [hm, hs, hg, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · simp [hm, hs, hg, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · have hs' : ¬ hashes.Sublist requested := fun h => hs (List.isSublist_iff_sublist.mpr h)
      simp [hm, hs, hs', throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [hm, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A response that passes the check marks only indices that the request asks for.

It holds requested transactions in order, and has one group of cells for each. -/
theorem of_checkCells {requested : List Hash32} {requestMask : CellMask} {blobs : List Nat}
    {hashes : List Hash32} {groups : List (List ByteArray)} {mask : CellMask}
    (h : checkCells requested requestMask blobs hashes groups mask = .ok ()) :
    mask.subset requestMask ∧ hashes.Sublist requested ∧ groups.length = hashes.length :=
  let ⟨hm, hs, hg, _⟩ := checkCells_eq_ok_iff.mp h
  ⟨hm, hs, hg⟩

/-- Two errors with one code come from one constructor. -/
theorem CellsError.code_injective (e₁ e₂ : CellsError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective CellsError.code

/-- The marked places of a list of 128 items are the marked indices of the bitmap. -/
private theorem map_snd_filter_zipIdx {α : Type} (mask : CellMask) {l : List α}
    (hl : l.length = CELL_INDICES) :
    ((l.zipIdx.filter fun p => mask.has p.2).map (·.2)) = mask.indices := by
  have h := List.filter_map (f := Prod.snd) (p := mask.has) (l := l.zipIdx)
  rw [List.zipIdx_map_snd, hl, ← List.range_eq_range'] at h
  unfold CellMask.indices
  rw [h]
  rfl

/-- The 128 proofs of blob `b` are a block of 128 items, when every blob has its proofs. -/
private theorem length_blobProofs {proofs : List Cryptography.Kzg.Bytes48} {n b : Nat}
    (counted : proofs.length = CELL_INDICES * n) (hb : b < n) :
    ((proofs.drop (b * CELL_INDICES)).take CELL_INDICES).length = CELL_INDICES := by
  simp only [CELL_INDICES] at counted ⊢
  simp only [List.length_take, List.length_drop]
  omega

/-- A flat map whose pieces all have length `k` has length `k` times the number of pieces. -/
private theorem length_flatMap_const {α β : Type} {k : Nat} {g : α → List β} {l : List α}
    (h : ∀ x ∈ l, (g x).length = k) : (l.flatMap g).length = l.length * k := by
  rw [List.length_flatMap, List.map_congr_left h]
  rw [List.map_const', List.sum_replicate_nat]

/-- Place `b * k + i` of a flat map of pieces of length `k` is place `i` of piece `b`. -/
private theorem getElem?_flatMap_const {α β : Type} {k : Nat} {g : α → List β} {l : List α}
    (h : ∀ x ∈ l, (g x).length = k) {b i : Nat} (hi : i < k) :
    (l.flatMap g)[b * k + i]? = l[b]?.bind fun x => (g x)[i]? := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    have hx : (g x).length = k := h x (by simp)
    cases b with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero,
        Option.bind_some]
      exact List.getElem?_append_left (by omega)
    | succ b =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ]
      rw [show (b + 1) * k + i = (g x).length + (b * k + i) by
        rw [hx, Nat.add_mul, Nat.one_mul, Nat.add_comm (b * k) k, Nat.add_assoc],
        List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ih fun y hy => h y (by simp [hy])

/-- Each blob of a group has one opening for each marked index. -/
private theorem length_blobOpenings {mask : CellMask}
    {commitments proofs : List Cryptography.Kzg.Bytes48}
    (counted : proofs.length = CELL_INDICES * commitments.length)
    {p : Cryptography.Kzg.Bytes48 × Nat} (hp : p ∈ commitments.zipIdx) :
    (((proofs.drop (p.2 * CELL_INDICES)).take CELL_INDICES).zipIdx.filter
      (fun q => mask.has q.2)).length = mask.count := by
  have hb : p.2 < commitments.length := by
    have := List.mem_zipIdx hp
    omega
  unfold CellMask.count
  have := congrArg List.length
    (map_snd_filter_zipIdx mask (length_blobProofs counted hb))
  simpa using this

/-- With 128 proofs per commitment, a group has one opening per blob and per marked index. -/
theorem length_cellOpenings {mask : CellMask} {commitments proofs : List Cryptography.Kzg.Bytes48}
    (counted : proofs.length = CELL_INDICES * commitments.length) :
    (cellOpenings mask commitments proofs).length = commitments.length * mask.count := by
  unfold cellOpenings
  rw [length_flatMap_const (k := mask.count), List.length_zipIdx]
  intro p hp
  have := length_blobOpenings (mask := mask) counted hp
  simpa using this

/-- The opening at place `b * count + i` is commitment `b`, marked index `i`, and its proof.

The marked index is `j`, and its proof is proof `128 b + j`. -/
theorem getElem?_cellOpenings {mask : CellMask}
    {commitments proofs : List Cryptography.Kzg.Bytes48}
    {b i j : Nat} {commitment proof : Cryptography.Kzg.Bytes48}
    (counted : proofs.length = CELL_INDICES * commitments.length)
    (hc : commitments[b]? = some commitment) (hj : mask.indices[i]? = some j)
    (hp : proofs[b * CELL_INDICES + j]? = some proof) :
    (cellOpenings mask commitments proofs)[b * mask.count + i]? = some (commitment, j, proof) := by
  have hbn : b < commitments.length := (List.getElem?_eq_some_iff.mp hc).1
  have hlen := length_blobProofs counted hbn
  have hmap := map_snd_filter_zipIdx mask hlen
  have hi : i < mask.count := (List.getElem?_eq_some_iff.mp hj).1
  have hj128 : j < CELL_INDICES := by
    have := List.mem_of_getElem? hj
    unfold CellMask.indices at this
    simpa using (List.mem_filter.mp this).1
  unfold cellOpenings
  rw [getElem?_flatMap_const (k := mask.count) _ hi, List.getElem?_zipIdx, hc]
  · simp only [Option.map_some, Option.bind_some, Nat.zero_add]
    -- The `i`-th kept item of the block is at place `j`, whose proof is proof `128 b + j`.
    have hk : (((proofs.drop (b * CELL_INDICES)).take CELL_INDICES).zipIdx.filter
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
  · intro p hp
    simpa using length_blobOpenings (mask := mask) counted hp

/-- The size check of the cells of a group succeeds exactly when the cells are the arrays. -/
private theorem mapM_cells_ok_iff {group : List ByteArray} {cells : List Cryptography.Kzg.Cell} :
    (group.mapM fun cell =>
      if h : cell.data.size = Cryptography.Kzg.Constants.BYTES_PER_CELL then
        (pure ⟨cell.data, h⟩ : Except CellsError Cryptography.Kzg.Cell)
      else throw (.cellSize cell.size)) = .ok cells ↔
      cells.map (·.toArray) = group.map (·.data) := by
  rw [mapM_eq_ok_iff]
  constructor
  · rintro ⟨hlen, H⟩
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < group.length := by simpa using h2
    have := H i hi
    simp only [List.getElem_map]
    by_cases hs : group[i].data.size = Cryptography.Kzg.Constants.BYTES_PER_CELL
    · simp only [hs, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at this
      rw [← this]
    · have hs' : ¬ group[i].size = Cryptography.Kzg.Constants.BYTES_PER_CELL := hs
      simp [hs', throw, throwThe, MonadExceptOf.throw] at this
  · intro h
    have hlen : cells.length = group.length := by simpa using congrArg List.length h
    refine ⟨hlen, fun i hi => ?_⟩
    have hc := congrArg (·[i]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hlen ▸ hi)] at hc
    have heq : cells[i].toArray = group[i].data := by simpa using hc
    have hs : group[i].data.size = Cryptography.Kzg.Constants.BYTES_PER_CELL := by
      rw [← heq]; exact cells[i].size_toArray
    simp only [hs, ↓reduceDIte, pure, Except.pure, Except.ok.injEq]
    exact Vector.toArray_inj.mp heq.symm

/-- The check of a group passes exactly when its counts hold and each cell is 2048 bytes.

The batch check must also pass on the openings that the layout gives its cells. -/
theorem verifyCellGroup_eq_ok_iff {setup : Cryptography.Kzg.TrustedSetup} {mask : CellMask}
    {index : Nat} {group : List ByteArray} {commitments proofs : List Cryptography.Kzg.Bytes48}
    {result : Bool} :
    verifyCellGroup setup mask index group commitments proofs = .ok result ↔
      proofs.length = CELL_INDICES * commitments.length ∧
      group.length = commitments.length * mask.count ∧
      ∃ cells : List Cryptography.Kzg.Cell, cells.map (·.toArray) = group.map (·.data) ∧
        Cryptography.Kzg.verifyCellKzgProofBatch setup
          ((cellOpenings mask commitments proofs).map (·.1)).toArray
          ((cellOpenings mask commitments proofs).map (·.2.1)).toArray cells.toArray
          ((cellOpenings mask commitments proofs).map (·.2.2)).toArray = .ok result := by
  unfold verifyCellGroup
  by_cases hp : proofs.length = CELL_INDICES * commitments.length
  · have hl := length_cellOpenings (mask := mask) hp
    by_cases hg : group.length = commitments.length * mask.count
    · have hg' : group.length = (cellOpenings mask commitments proofs).length := by omega
      simp only [hp, hg, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
      have hne : commitments.length * mask.count = (cellOpenings mask commitments proofs).length :=
        hl.symm
      simp only [hne, not_true_eq_false, ↓reduceIte]
      generalize hm : (group.mapM fun cell =>
        if h : cell.data.size = Cryptography.Kzg.Constants.BYTES_PER_CELL then
          (pure ⟨cell.data, h⟩ : Except CellsError Cryptography.Kzg.Cell)
        else throw (.cellSize cell.size)) = r
      cases r with
      | error e =>
        simp only [bind, Except.bind, reduceCtorEq, false_iff, not_exists]
        intro cells hcells
        have := mapM_cells_ok_iff.mpr hcells.1
        rw [hm] at this
        cases this
      | ok cs =>
        have hcs := mapM_cells_ok_iff.mp hm
        simp only [bind, Except.bind, mapError_ok_iff]
        constructor
        · intro h
          exact ⟨cs, hcs, h⟩
        · rintro ⟨cells, hcells, h⟩
          have : cells = cs := by
            exact (List.map_inj_right fun a b hab => Vector.toArray_inj.mp hab).mp
              (hcells.trans hcs.symm)
          rw [← this]
          exact h
    · have hg' : ¬ group.length = (cellOpenings mask commitments proofs).length := by omega
      simp [hp, hg, hg', throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A monadic all over a list succeeds with `true` exactly when every item does. -/
private theorem allM_ok_true_iff {ε α : Type} {f : α → Except ε Bool} {xs : List α} :
    xs.allM f = .ok true ↔ ∀ x ∈ xs, f x = .ok true := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    rw [List.allM_cons, List.forall_mem_cons, ← ih]
    cases hx : f x with
    | error e => simp [bind, Except.bind]
    | ok b => cases b <;> simp [bind, Except.bind, pure, Except.pure]

/-- A response passes the cell check exactly when each transaction has a group that passes. -/
theorem verifyCells_eq_ok_true_iff {setup : Cryptography.Kzg.TrustedSetup} {mask : CellMask}
    {groups : List (List ByteArray)}
    {transactions : List (List Cryptography.Kzg.Bytes48 × List Cryptography.Kzg.Bytes48)} :
    verifyCells setup mask groups transactions = .ok true ↔
      ∃ same : groups.length = transactions.length, ∀ (i : Nat) (h : i < groups.length),
        verifyCellGroup setup mask i groups[i] transactions[i].1 transactions[i].2 = .ok true := by
  unfold verifyCells
  by_cases hlen : groups.length = transactions.length
  · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, exists_true_left]
    rw [allM_ok_true_iff, List.forall_mem_iff_forall_getElem]
    simp only [List.length_zip, List.length_range, List.getElem_zip, List.getElem_range, hlen,
      Nat.min_self]
  · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end EthLib.Execution.Network
