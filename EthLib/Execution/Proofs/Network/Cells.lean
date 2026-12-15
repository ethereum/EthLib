module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Network.Cells
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the cells of eth/72

A response of cells passes the check exactly when it keeps the rules of a Cells answer.

A bitmap of cell indices marks each index by one bit of its 16 bytes.

A subset of a bitmap counts no more indices than the bitmap that holds it.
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
    -- Bits count from the least significant bit.
    --
    -- The source fixes no bit order.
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
  unfold CellMask.count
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
  unfold CellMask.count
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun i _ hi => CellMask.subset_eq_true_iff.mp h i hi

/-- A subset with the same count as its containing bitmap equals that bitmap. -/
theorem CellMask.eq_of_subset_of_count_eq {a b : CellMask} (hsub : a.subset b = true)
    (hcount : a.count = b.count) : a = b := by
  -- Filtering the indices marked by `a` through `b` keeps every index.
  have hfilter : ((List.range CELL_INDICES).filter a.has).filter b.has =
      (List.range CELL_INDICES).filter a.has :=
    List.filter_eq_self.mpr fun i hi =>
      CellMask.subset_eq_true_iff.mp hsub i (List.mem_filter.mp hi).2
  have hsublist := (List.filter_sublist (p := a.has) (l := List.range CELL_INDICES)).filter b.has
  rw [hfilter] at hsublist
  have hindices := hsublist.eq_of_length hcount
  have hhas (i : Nat) (hi : i < CELL_INDICES) : a.has i = b.has i := by
    have hmem : i ∈ (List.range CELL_INDICES).filter a.has ↔
        i ∈ (List.range CELL_INDICES).filter b.has := by rw [hindices]
    apply Bool.eq_iff_iff.mpr
    simpa only [List.mem_filter, List.mem_range, hi, true_and] using hmem
  -- Bit `j` of byte `k` has cell index `8 * k + j`.
  apply Vector.ext
  intro k hk
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hdiv : (8 * k + j) / 8 = k := by omega
  have hmod : (8 * k + j) % 8 = j := by omega
  have has_bit (mask : CellMask) : mask.has (8 * k + j) = mask[k].toNat.testBit j := by
    simp only [CellMask.has, hdiv, hmod, hk, ↓reduceDIte, shift_and_one _ hj]
  simp only [BitVec.getElem_eq_testBit_toNat, UInt8.toNat_toBitVec, ← has_bit]
  refine hhas (8 * k + j) ?_
  unfold CELL_INDICES
  omega

/-- A bitmap marks at most 128 indices. -/
theorem CellMask.count_le (mask : CellMask) : mask.count ≤ 128 := by
  simpa only [CellMask.count, List.length_range, CELL_INDICES] using
    List.length_filter_le mask.has (List.range CELL_INDICES)

/-- The count is zero exactly when the bitmap marks no index. -/
theorem CellMask.count_eq_zero_iff {mask : CellMask} :
    mask.count = 0 ↔ ∀ i, mask.has i = false := by
  unfold CellMask.count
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

/-- A checked response with the same index count as the request has the same bitmap. -/
theorem mask_eq_of_checkCells_of_count_eq {requested : List Hash32} {requestMask : CellMask}
    {blobs : List Nat} {hashes : List Hash32} {groups : List (List ByteArray)} {mask : CellMask}
    (h : checkCells requested requestMask blobs hashes groups mask = .ok ())
    (hcount : mask.count = requestMask.count) : mask = requestMask :=
  CellMask.eq_of_subset_of_count_eq (checkCells_eq_ok_iff.mp h).1 hcount

/-- Two errors with one code come from one constructor. -/
theorem CellsError.code_injective (e₁ e₂ : CellsError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective CellsError.code

end EthLib.Execution.Network
