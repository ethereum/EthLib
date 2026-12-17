module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Shake
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingPacking
public import EthLib.Serialization.Proofs.Ssz.Merkle.Tree
public import EthLib.Serialization.Proofs.Ssz.Packing
public import EthLib.Serialization.Ssz.Eip8526.Packing

/-!
# Proofs: EIP-8526 hash sizes, tree evaluation, and whole-element packing

Establishes 40-byte widths, subtree equivalence, injectivity, and fast-path packing identities.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

/-- Every SHAKE256/320 digest is 40 bytes wide. -/
@[simp] theorem shake256_320_size (msg : ByteArray) :
    (shake256_320 msg).size = bytesPerChunk40 :=
  EthLib.Cryptography.Hash.Keccak.shake256_size msg bytesPerChunk40

/-- The zero 40-byte node has size 40. -/
@[simp] theorem zeroChunk40_size : zeroChunk40.size = bytesPerChunk40 := by
  change (Array.replicate bytesPerChunk40 (0 : UInt8)).size = bytesPerChunk40
  exact Array.size_replicate

/-- Folding two nodes with `combine40` produces a 40-byte node. -/
@[simp] theorem combine40_size (left right : Bytes) :
    (combine40 left right).size = bytesPerChunk40 :=
  shake256_320_size _

/-- Extending a 32-byte word with 8 zeros yields a 40-byte word. -/
theorem extendWord40_size {word : Bytes} (h : word.size = bytesPerChunk) :
    (extendWord40 word).size = bytesPerChunk40 := by
  rw [extendWord40, ByteArray.size_append, h]
  rfl

/-- `extendWord40` is injective on equal-size inputs. -/
theorem extendWord40_injective {a b : Bytes} (hsize : a.size = b.size)
    (heq : extendWord40 a = extendWord40 b) : a = b := by
  have hdata := congrArg ByteArray.data heq
  simp only [extendWord40, ByteArray.data_append] at hdata
  have ⟨hl, _⟩ := Array.append_inj hdata hsize
  exact ByteArray.ext hl

/-- `padToChunk40` produces a 40-byte chunk whenever it succeeds. -/
theorem padToChunk40_size {part chunk : Bytes} (h : padToChunk40 part = .ok chunk) :
    chunk.size = bytesPerChunk40 := by
  unfold padToChunk40 at h
  split at h
  · rename_i hle
    cases h
    rw [ByteArray.size_append]
    change part.size + (Array.replicate (bytesPerChunk40 - part.size) (0 : UInt8)).size =
      bytesPerChunk40
    rw [Array.size_replicate]
    omega
  · cases h

/-- `checkChunk40` accepts a node iff its size is 40. -/
theorem checkChunk40_ok_iff {node : Bytes} :
    checkChunk40 node = .ok () ↔ node.size = bytesPerChunk40 := by
  unfold checkChunk40
  by_cases h : node.size = bytesPerChunk40 <;> simp [h]

/-- `checkChunks40` accepts a list iff every node in it has size 40. -/
theorem checkChunks40_ok_iff {nodes : List Bytes} :
    checkChunks40 nodes = .ok () ↔ ∀ n ∈ nodes, n.size = bytesPerChunk40 := by
  induction nodes with
  | nil => simp [checkChunks40]
  | cons hd tl ih =>
    simp only [checkChunks40, List.mem_cons, forall_eq_or_imp]
    cases hhd : checkChunk40 hd with
    | error e =>
      have hne : hd.size ≠ bytesPerChunk40 := by
        intro heq; rw [checkChunk40_ok_iff.mpr heq] at hhd; cases hhd
      simp [hne, bind, Except.bind]
    | ok u =>
      have heq := checkChunk40_ok_iff.mp hhd
      simp only [bind, Except.bind, heq, true_and]
      exact ih

/-- Every entry of `zeroRoot combine40 zeroChunk40` has size 40. -/
@[simp] theorem zeroRoot40_size (depth : Nat) :
    (zeroRoot combine40 zeroChunk40 depth).size = bytesPerChunk40 := by
  cases depth with
  | zero => rw [zeroRoot_zero]; exact zeroChunk40_size
  | succ d => rw [zeroRoot_succ]; exact combine40_size _ _

private theorem zeroRootM_record_gen (f : Bytes → Bytes → Bytes) (z : Bytes) (depth : Nat)
    (table : Array Bytes) :
    let record : Bytes → Bytes → StateM (Array Bytes) Bytes := fun left right =>
      modifyGet fun (t : Array Bytes) => let parent := f left right; (parent, t.push parent)
    ((zeroRootM record z depth).run table).1 = zeroRoot f z depth ∧
    ((zeroRootM record z depth).run table).2 =
      table ++ Array.ofFn (n := depth) fun i => zeroRoot f z (i.val + 1) := by
  let record : Bytes → Bytes → StateM (Array Bytes) Bytes := fun left right =>
    modifyGet fun (t : Array Bytes) => let parent := f left right; (parent, t.push parent)
  change ((zeroRootM record z depth).run table).1 = _ ∧
    ((zeroRootM record z depth).run table).2 = _
  induction depth generalizing table with
  | zero =>
    exact ⟨rfl, by simp [zeroRootM, StateT.run, pure, StateT.pure]⟩
  | succ d ih =>
    have hprev := ih table
    unfold zeroRootM
    dsimp only [bind, StateT.bind, StateT.run]
    cases hrun : (zeroRootM record z d).run table with
    | mk a s =>
      have hrun' : (zeroRootM record z d) table = (a, s) := hrun
      rw [hrun']
      rw [hrun] at hprev
      obtain ⟨ha, hs⟩ := hprev
      subst ha; subst hs
      refine ⟨rfl, ?_⟩
      change (table ++ Array.ofFn fun i : Fin d => zeroRoot f z (i.val + 1)).push
          (f (zeroRoot f z d) (zeroRoot f z d)) = _
      apply Array.ext
      · simp [Array.size_append, Array.size_push]
      · intro i hi1 hi2
        by_cases hlt : i < table.size
        · simp [hlt]
        · by_cases hlt2 : i < table.size + d
          · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_append_right (by omega),
              Array.getElem_append_right (by omega), Array.getElem_ofFn, Array.getElem_ofFn]
          · have heq : i = table.size + d := by simp [Array.size_push] at hi1; omega
            subst heq
            simp [Array.getElem_push, Array.getElem_append_right (Nat.le_add_right table.size d),
              zeroRoot_succ]

/-- The cached zero-subtree table matches `zeroRoot combine40 zeroChunk40` at every depth. -/
theorem zeroSubtree40_eq (depth : Nat) :
    zeroSubtree40 depth = zeroRoot combine40 zeroChunk40 depth := by
  have htbl : zeroRoots40 =
      Array.ofFn (n := maxZeroDepth + 1) fun i => zeroRoot combine40 zeroChunk40 i.val := by
    have h := (zeroRootM_record_gen combine40 zeroChunk40 maxZeroDepth #[zeroChunk40]).2
    unfold zeroRoots40
    rw [h]
    apply Array.ext
    · simp only [Array.size_append, Array.size_ofFn]
      decide
    · intro i hi1 hi2
      cases i with
      | zero => simp [zeroRoot_zero]
      | succ j => simp
  unfold zeroSubtree40
  rw [htbl]
  by_cases hle : depth < maxZeroDepth + 1 <;> simp [hle]

/-- Every cached or computed 40-byte zero subtree root has size 40. -/
@[simp] theorem zeroSubtree40_size (depth : Nat) :
    (zeroSubtree40 depth).size = bytesPerChunk40 := by
  rw [zeroSubtree40_eq]
  exact zeroRoot40_size depth

/-- Sparse `subtreeAt40` equals the generic perfect-tree fold over padded 40-byte leaves. -/
theorem subtreeAt40_eq (chunks : Array Bytes) (depth start : Nat) :
    subtreeAt40 chunks depth start =
      subtreeRoot combine40 depth (fun i => padded zeroChunk40 chunks (start + i)) := by
  induction depth generalizing start with
  | zero =>
    unfold subtreeAt40
    rw [subtreeRoot_zero]
    unfold padded
    by_cases h : chunks.size ≤ start
    · have hnone : chunks[start]? = none := Array.getElem?_eq_none h
      simp [h, zeroSubtree40_eq, zeroRoot_zero]
    · simp [h, Array.getElem?_eq_getElem (Nat.lt_of_not_le h)]
  | succ d ih =>
    unfold subtreeAt40
    by_cases h : chunks.size ≤ start
    · simp only [h, ↓reduceDIte, zeroSubtree40_eq]
      have hall : ∀ i, padded zeroChunk40 chunks (start + i) = zeroChunk40 := by
        intro i
        unfold padded
        rw [Array.getElem?_eq_none (by omega)]
        rfl
      rw [subtreeRoot_congr combine40 (d + 1) (fun i _ => hall i), subtreeRoot_const_zero]
    · simp only [h, ↓reduceDIte]
      rw [subtreeRoot_halves, ih start, ih (start + 2 ^ d)]
      congr 1
      apply congrArg (subtreeRoot combine40 d)
      funext i
      congr 1
      omega

/-- Every chunk produced by `packBytes40` has size 40. -/
theorem packBytes40_chunk_size (data : Bytes) (i : Nat) (within : i < (packBytes40 data).size) :
    ((packBytes40 data)[i]'within).size = bytesPerChunk40 := by
  simp only [packBytes40, Array.getElem_ofFn]
  rw [ByteArray.size_append]
  change (data.extract (i * bytesPerChunk40) (i * bytesPerChunk40 + bytesPerChunk40)).size +
    (Array.replicate (bytesPerChunk40 -
      (data.extract (i * bytesPerChunk40) (i * bytesPerChunk40 + bytesPerChunk40)).size)
      (0 : UInt8)).size = bytesPerChunk40
  rw [Array.size_replicate]
  have hle : (data.extract (i * bytesPerChunk40) (i * bytesPerChunk40 + bytesPerChunk40)).size ≤
      bytesPerChunk40 := by
    rw [ByteArray.size_extract]
    omega
  omega

/-- Every chunk in `(packBytes40 data).toList` has size 40. -/
theorem packBytes40_mem_size (data : Bytes) :
    ∀ chunk ∈ (packBytes40 data).toList, chunk.size = bytesPerChunk40 := by
  intro chunk hmem
  rw [Array.mem_toList_iff] at hmem
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
  exact packBytes40_chunk_size data i hi

/-- Byte `j < 40` of chunk `i` of `packBytes40 data` equals `data[40*i + j]` inside `data`. -/
theorem packBytes40_get (data : Bytes) (i j : Nat) (node : i < (packBytes40 data).size)
    (within : i * bytesPerChunk40 + j < data.size) (inChunk : j < bytesPerChunk40) :
    ((packBytes40 data)[i]'node).data[j]'
      (by rw [← ByteArray.size, packBytes40_chunk_size]; exact inChunk) =
      data.data[i * bytesPerChunk40 + j]'within := by
  simp only [packBytes40, Array.getElem_ofFn, ByteArray.data_append]
  have hex : (data.extract (i * bytesPerChunk40) (i * bytesPerChunk40 + bytesPerChunk40)).size =
      min (i * bytesPerChunk40 + bytesPerChunk40) data.size - i * bytesPerChunk40 :=
    ByteArray.size_extract
  have hjlt : j < (data.extract (i * bytesPerChunk40)
      (i * bytesPerChunk40 + bytesPerChunk40)).data.size := by
    rw [← ByteArray.size, hex]; omega
  rw [Array.getElem_append_left hjlt]
  exact ByteArray.getElem_extract (by omega)

/-- `packBytes40` is injective on byte arrays of equal length. -/
theorem packBytes40_injective {left right : Bytes} (lengths : left.size = right.size)
    (packed : packBytes40 left = packBytes40 right) : left = right := by
  apply ByteArray.ext
  apply Array.ext
  · exact lengths
  · intro idx hleft hright
    have hleft_sz : idx < left.size := hleft
    have hright_sz : idx < right.size := hright
    have hi : idx / bytesPerChunk40 < (packBytes40 left).size := by
      simp only [packBytes40, Array.size_ofFn, chunksForBytes40, bytesPerChunk40]
      omega
    have hj : idx % bytesPerChunk40 < bytesPerChunk40 := Nat.mod_lt _ (by decide)
    have hdecomp : idx / bytesPerChunk40 * bytesPerChunk40 + idx % bytesPerChunk40 = idx := by
      have := Nat.div_add_mod idx bytesPerChunk40
      rw [Nat.mul_comm] at this
      exact this
    have hl := packBytes40_get left (idx / bytesPerChunk40) (idx % bytesPerChunk40) hi
      (by rw [hdecomp]; exact hleft_sz) hj
    have hr := packBytes40_get right (idx / bytesPerChunk40) (idx % bytesPerChunk40)
      (packed ▸ hi) (by rw [hdecomp]; exact hright_sz) hj
    have hchunk : (packBytes40 left)[idx / bytesPerChunk40]'hi =
        (packBytes40 right)[idx / bytesPerChunk40]'(packed ▸ hi) := by
      congr 1
    have hbyte : ((packBytes40 left)[idx / bytesPerChunk40]'hi).data[idx % bytesPerChunk40]'(by
          rw [← ByteArray.size, packBytes40_chunk_size]; exact hj) =
        ((packBytes40 right)[idx / bytesPerChunk40]'(packed ▸ hi)).data[idx % bytesPerChunk40]'(by
          rw [← ByteArray.size, packBytes40_chunk_size]; exact hj) := by
      congr 1
      exact congrArg ByteArray.data hchunk
    rw [hl, hr] at hbyte
    simpa [hdecomp] using hbyte

/-- Empty bit arrays pack to zero 40-byte chunks. -/
theorem packBits40_empty : packBits40 #[] = #[] := by
  simp [packBits40]

/-- Every chunk produced by `packBits40` has size 40. -/
theorem packBits40_width (bits : Array Bool) :
    ∀ chunk ∈ (packBits40 bits).toList, chunk.size = bytesPerChunk40 := by
  unfold packBits40
  split
  · simp
  · exact packBytes40_mem_size _

/-- `packBits40` is injective on bit arrays of equal length. -/
theorem packBits40_injective {left right : Array Bool} (lengths : left.size = right.size)
    (packed : packBits40 left = packBits40 right) : left = right := by
  by_cases hempty : left.isEmpty
  · have hl0 : left.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hempty
    exact Array.ext lengths (fun i hi _ => by omega)
  · have hne : ¬right.isEmpty := by
      intro hr
      have hr0 := Array.isEmpty_iff_size_eq_zero.mp hr
      have hl0 : left.size = 0 := by omega
      exact hempty (Array.isEmpty_iff_size_eq_zero.mpr hl0)
    simp only [packBits40, hempty, hne, Bool.false_eq_true, ↓reduceIte] at packed
    have hbytes := packBytes40_injective (by simp [packBits, ByteArray.size, lengths]) packed
    rw [← lengths] at hbytes
    exact packBits_injective lengths (by show left.size ≤ ((left.size + 7) / 8) * 8; omega) hbytes

/-- Empty basic sequences pack to zero 40-byte chunks. -/
theorem packBasic40_empty {element : Desc} {n : Nat} (valid : itemsPerChunk40 element = .ok n) :
    packBasic40 element [] = .ok #[] := by
  have hpos : n ≠ 0 := by
    unfold itemsPerChunk40 basicByteWidth at valid
    cases element with
    | bool => simp [bytesPerChunk40, bind, Except.bind, pure, Except.pure] at valid; omega
    | uint w =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
      split at valid
      · rename_i hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp [bytesPerChunk40, bind, Except.bind, pure, Except.pure] at valid; omega)
      · simp [bind, Except.bind] at valid
    | _ => simp [bind, Except.bind] at valid
  unfold packBasic40
  rw [valid]
  simp only [serializeEach, bind, Except.bind, pure, Except.pure]
  unfold packGroups40
  have hdiv0 : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
  simp [hpos, hdiv0]

private theorem serializeEach_length_and_width {element : Desc} {w : Nat}
    (hw : basicByteWidth element = .ok w) :
    ∀ {values : List Value} {parts : List Bytes},
      serializeEach element values = .ok parts →
      parts.length = values.length ∧ ∀ p ∈ parts, p.size = w := by
  have hser_sz : ∀ {v : Value} {b : Bytes}, serialize element v = .ok b → b.size = w := by
    intro v b hser
    cases element with
    | bool =>
      cases hw
      cases v <;> simp [serialize] at hser
      cases hser
      rfl
    | uint u =>
      simp only [basicByteWidth, List.mem_cons, List.not_mem_nil, or_false] at hw
      split at hw
      · cases hw
        cases v <;> simp [serialize] at hser
        split at hser
        · cases hser
          exact uintBytes_size _ _
        · cases hser
      · cases hw
    | _ => cases hw
  have hfrom : ∀ (values : List Value) (acc parts : List Bytes),
      (∀ p ∈ acc, p.size = w) →
      serializeEachFrom element values acc = .ok parts →
      parts.length = acc.length + values.length ∧ ∀ p ∈ parts, p.size = w := by
    intro values
    induction values with
    | nil =>
      intro acc parts hacc hser
      simp only [serializeEachFrom, Except.ok.injEq] at hser
      subst hser
      exact ⟨by simp, fun p hp => hacc p (List.mem_reverse.mp hp)⟩
    | cons v vs ih =>
      intro acc parts hacc hser
      simp only [serializeEachFrom, bind, Except.bind] at hser
      cases h1 : serialize element v with
      | error _ => rw [h1] at hser; cases hser
      | ok b =>
        rw [h1] at hser
        have hacc' : ∀ p ∈ b :: acc, p.size = w := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hser_sz h1
          · exact hacc p hp'
        obtain ⟨hlen, hw'⟩ := ih (b :: acc) parts hacc' hser
        exact ⟨by simp [hlen]; omega, hw'⟩
  intro values parts hser
  cases values with
  | nil =>
    simp only [serializeEach, Except.ok.injEq] at hser
    subst hser
    exact ⟨rfl, fun _ h => by cases h⟩
  | cons v vs =>
    simp only [serializeEach, bind, Except.bind] at hser
    cases h1 : serialize element v with
    | error _ => rw [h1] at hser; cases hser
    | ok b =>
      rw [h1] at hser
      have hacc : ∀ p ∈ [b], p.size = w := by
        intro p hp; rw [List.mem_singleton] at hp; subst hp; exact hser_sz h1
      obtain ⟨hlen, hw'⟩ := hfrom vs [b] parts hacc hser
      exact ⟨by simp [hlen]; omega, hw'⟩

/-- Chunk count produced by `packBasic40`. -/
theorem packBasic40_size {element : Desc} {values : List Value} {chunks : Array Bytes} {n : Nat}
    (items : itemsPerChunk40 element = .ok n)
    (packed : packBasic40 element values = .ok chunks) :
    chunks.size = (values.length + n - 1) / n := by
  cases hw : basicByteWidth element with
  | error e => simp [itemsPerChunk40, hw, bind, Except.bind] at items
  | ok w =>
    have hpos : n ≠ 0 := by
      unfold itemsPerChunk40 at items
      rw [hw] at items
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at items
      subst items
      unfold basicByteWidth at hw
      cases element with
      | bool => cases hw; decide
      | uint u =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        split at hw
        · rename_i hu; cases hw
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · cases hw
      | _ => cases hw
    unfold packBasic40 at packed
    rw [items] at packed
    simp only [bind, Except.bind] at packed
    cases hser : serializeEach element values with
    | error e => rw [hser] at packed; cases packed
    | ok parts =>
      rw [hser] at packed
      cases packed
      have hlen := (serializeEach_length_and_width hw hser).1
      simp [packGroups40, hpos, hlen]

/-- Size of `concatParts` is the sum of its piece sizes. -/
theorem concatParts_size (parts : List Bytes) :
    (concatParts parts).size = (parts.map ByteArray.size).sum := by
  have hfold : ∀ (acc : Bytes) (ps : List Bytes),
      (ps.foldl (fun a p => a ++ p) acc).size = acc.size + (ps.map ByteArray.size).sum := by
    intro acc ps
    induction ps generalizing acc with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ByteArray.size_append]
      omega
  have := hfold .empty parts
  simpa [concatParts] using this

/-- Uniform width `w` parts concatenate to total size `parts.length * w`. -/
theorem concatParts_size_uniform {w : Nat} {parts : List Bytes}
    (hw : ∀ p ∈ parts, p.size = w) : (concatParts parts).size = parts.length * w := by
  rw [concatParts_size]
  induction parts with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, hw p List.mem_cons_self,
      ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)), Nat.succ_mul]
    omega

/-- Every chunk from `packGroups40` on uniform width `w` with `perChunk * w ≤ 40` has size 40. -/
theorem packGroups40_width {perChunk w : Nat} {parts : List Bytes}
    (hfit : perChunk * w ≤ bytesPerChunk40)
    (hw : ∀ p ∈ parts, p.size = w) :
    ∀ chunk ∈ (packGroups40 perChunk parts).toList, chunk.size = bytesPerChunk40 := by
  unfold packGroups40
  split
  · simp
  · intro chunk hmem
    rw [Array.mem_toList_iff] at hmem
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
    simp only [Array.getElem_ofFn]
    rw [ByteArray.size_append]
    let slice := (parts.toArray.extract (i * perChunk) (i * perChunk + perChunk)).toList
    change (concatParts slice).size +
        (Array.replicate (bytesPerChunk40 - (concatParts slice).size) (0 : UInt8)).size =
      bytesPerChunk40
    rw [Array.size_replicate]
    have hslice_eq : slice = (parts.drop (i * perChunk)).take perChunk := by
      simp [slice, Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    have hslice_w : ∀ p ∈ slice, p.size = w := by
      intro p hp
      rw [hslice_eq] at hp
      exact hw p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
    have hslice_len : slice.length ≤ perChunk := by
      rw [hslice_eq, List.length_take]
      omega
    have hsz : (concatParts slice).size ≤ bytesPerChunk40 := by
      rw [concatParts_size_uniform hslice_w]
      exact Nat.le_trans (Nat.mul_le_mul_right w hslice_len) hfit
    omega

/-- Whole-element byte width of every basic type fits cleanly: `(40 / w) * w ≤ 40`. -/
theorem itemsPerChunk40_mul_le {element : Desc} {w n : Nat}
    (hw : basicByteWidth element = .ok w)
    (hn : itemsPerChunk40 element = .ok n) :
    n * w ≤ bytesPerChunk40 ∧ 0 < w ∧ 0 < n := by
  unfold itemsPerChunk40 at hn
  rw [hw] at hn
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hn
  subst hn
  unfold basicByteWidth at hw
  cases element with
  | bool => cases hw; decide
  | uint u =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    split at hw
    · rename_i hu
      cases hw
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · cases hw
  | _ => cases hw

/-- Every chunk produced by `packBasic40` has size 40. -/
theorem packBasic40_width {element : Desc} {values : List Value} {chunks : Array Bytes}
    (packed : packBasic40 element values = .ok chunks) :
    ∀ chunk ∈ chunks.toList, chunk.size = bytesPerChunk40 := by
  unfold packBasic40 at packed
  cases hn : itemsPerChunk40 element with
  | error e => rw [hn] at packed; cases packed
  | ok n =>
    rw [hn] at packed
    simp only [bind, Except.bind] at packed
    cases hser : serializeEach element values with
    | error e => rw [hser] at packed; cases packed
    | ok parts =>
      rw [hser] at packed
      cases packed
      cases hw : basicByteWidth element with
      | error e => simp [itemsPerChunk40, hw, bind, Except.bind] at hn
      | ok w =>
        exact packGroups40_width (itemsPerChunk40_mul_le hw hn).1
          (serializeEach_length_and_width hw hser).2

private theorem concatParts_append (a b : List Bytes) :
    concatParts (a ++ b) = concatParts a ++ concatParts b := by
  have hfold : ∀ (acc : Bytes) (xs : List Bytes),
      xs.foldl (fun s x => s ++ x) acc = acc ++ concatParts xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [concatParts]
    | cons x xs ih =>
      simp only [List.foldl_cons, concatParts]
      rw [ih, ih (ByteArray.empty ++ x), ByteArray.empty_append, ByteArray.append_assoc]
  simp only [concatParts, List.foldl_append]
  exact hfold _ _

private theorem concatParts_extract_uniform {w : Nat} (ps : List Bytes) (start count : Nat)
    (hpw : ∀ p ∈ ps, p.size = w) :
    (concatParts ps).extract (start * w) ((start + count) * w) =
      concatParts ((ps.toArray.extract start (start + count)).toList) := by
  have hsplit : ps = ps.take start ++ ((ps.drop start).take count ++ ps.drop (start + count)) := by
    have h1 := (List.take_append_drop start ps).symm
    have h2 := (List.take_append_drop count (ps.drop start)).symm
    rw [List.drop_drop] at h2
    rw [← h2]
    exact h1
  have hslice_eq : (ps.toArray.extract start (start + count)).toList =
      (ps.drop start).take count := by
    simp [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  rw [hslice_eq]
  have hcat_eq : concatParts ps = concatParts (ps.take start) ++
      (concatParts ((ps.drop start).take count) ++ concatParts (ps.drop (start + count))) := by
    rw [← concatParts_append, ← concatParts_append, ← hsplit]
  rw [hcat_eq]
  have htake_sz : (concatParts (ps.take start)).size = (min start ps.length) * w := by
    rw [concatParts_size_uniform (fun p hp => hpw p (List.mem_of_mem_take hp)), List.length_take]
  have hmid_sz : (concatParts ((ps.drop start).take count)).size =
      (min count (ps.length - start)) * w := by
    rw [concatParts_size_uniform
      (fun p hp => hpw p (List.mem_of_mem_drop (List.mem_of_mem_take hp))),
      List.length_take, List.length_drop]
  have hdrop_sz : (concatParts (ps.drop (start + count))).size =
      (ps.length - (start + count)) * w := by
    rw [concatParts_size_uniform (fun p hp => hpw p (List.mem_of_mem_drop hp)), List.length_drop]
  apply ByteArray.ext
  apply Array.ext
  · change (ByteArray.extract _ _ _).size = (concatParts _).size
    rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append,
      htake_sz, hmid_sz, hdrop_sz]
    by_cases h1 : start ≤ ps.length
    · by_cases h2 : start + count ≤ ps.length
      · have m1 : min start ps.length = start := Nat.min_eq_left h1
        have m2 : min count (ps.length - start) = count := Nat.min_eq_left (by omega)
        rw [m1, m2, Nat.add_mul]
        omega
      · have m1 : min start ps.length = start := Nat.min_eq_left h1
        have m2 : min count (ps.length - start) = ps.length - start := Nat.min_eq_right (by omega)
        have hd0 : ps.length - (start + count) = 0 := by omega
        rw [m1, m2, hd0, Nat.zero_mul, Nat.add_zero, Nat.add_mul]
        have hle : (ps.length - start) * w ≤ count * w := Nat.mul_le_mul_right w (by omega)
        omega
    · have m1 : min start ps.length = ps.length := Nat.min_eq_right (by omega)
      have hsub0 : ps.length - start = 0 := by omega
      have hd0 : ps.length - (start + count) = 0 := by omega
      have hge : ps.length * w ≤ start * w := Nat.mul_le_mul_right w (by omega)
      rw [m1, hsub0, hd0, Nat.min_zero, Nat.zero_mul, Nat.add_zero]
      omega
  · intro k hk1 hk2
    have hk_ext : k < (ByteArray.extract (concatParts (ps.take start) ++
        (concatParts ((ps.drop start).take count) ++ concatParts (ps.drop (start + count))))
        (start * w) ((start + count) * w)).size := hk1
    change (ByteArray.extract (concatParts (ps.take start) ++
        (concatParts ((ps.drop start).take count) ++ concatParts (ps.drop (start + count))))
        (start * w) ((start + count) * w))[k]'hk_ext = _
    rw [ByteArray.getElem_extract hk_ext]
    have hstart_le : start ≤ ps.length := by
      by_contra hlt
      have hm0 : (concatParts ((ps.drop start).take count)).size = 0 := by
        rw [hmid_sz, show ps.length - start = 0 by omega]
        simp
      change k < (concatParts ((ps.drop start).take count)).size at hk2
      omega
    have htake_eq : (concatParts (ps.take start)).data.size = start * w := by
      change (concatParts (ps.take start)).size = start * w
      rw [htake_sz, Nat.min_eq_left hstart_le]
    change (concatParts (ps.take start) ++
      (concatParts ((ps.drop start).take count) ++
        concatParts (ps.drop (start + count)))).data[start * w + k]'_ = _
    simp only [ByteArray.data_append]
    rw [Array.getElem_append_right (by omega)]
    have hsub : start * w + k - (concatParts (ps.take start)).data.size = k := by omega
    simp only [hsub]
    rw [Array.getElem_append_left hk2]

private theorem ceil_div_mul (n p w : Nat) (hp : 0 < p) (hw : 0 < w) :
    (n + p - 1) / p = (n * w + p * w - 1) / (p * w) := by
  have hmul : n * w + p * w - 1 = w * (n + p - 1) + (w - 1) := by
    rw [Nat.mul_comm w (n + p - 1), Nat.sub_mul, Nat.add_mul, Nat.one_mul]
    have : w ≤ p * w := Nat.le_mul_of_pos_left w hp
    omega
  rw [hmul, Nat.mul_comm p w, ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div hw, Nat.div_eq_of_lt (show w - 1 < w by omega), Nat.add_zero]

/--
**Whole-element packing identity for `≤ 8`-byte basic types (`Dense40`).**

Whole-element packing equals dense `packBytes40` whenever `size_of(B) ≤ 8`.
-/
theorem packBasic40_eq_dense {element : Desc} {values : List Value} {parts : List Bytes} {w : Nat}
    (hw : basicByteWidth element = .ok w) (small : w ≤ 8)
    (encoded : serializeEach element values = .ok parts) :
    packBasic40 element values = .ok (packBytes40 (concatParts parts)) := by
  have hdiv : (bytesPerChunk40 / w) * w = bytesPerChunk40 ∧ 0 < bytesPerChunk40 / w ∧ 0 < w := by
    unfold basicByteWidth at hw
    cases element with
    | bool => cases hw; decide
    | uint u =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      split at hw
      · rename_i hu; cases hw
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · omega
        · omega
      · cases hw
    | _ => cases hw
  have hparts_w := (serializeEach_length_and_width hw encoded).2
  have hn : itemsPerChunk40 element = .ok (bytesPerChunk40 / w) := by
    simp [itemsPerChunk40, hw, bind, Except.bind, pure, Except.pure]
  unfold packBasic40
  rw [hn, encoded]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  have hnz : (bytesPerChunk40 / w == 0) = false := beq_false_of_ne (by omega)
  unfold packGroups40 packBytes40
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  generalize hpc : bytesPerChunk40 / w = perChunk
  have hdiv' : perChunk * w = bytesPerChunk40 ∧ 0 < perChunk ∧ 0 < w := hpc ▸ hdiv
  have hlen : (parts.length + perChunk - 1) / perChunk =
      chunksForBytes40 (concatParts parts).size := by
    rw [concatParts_size_uniform hparts_w, chunksForBytes40, ← hdiv'.1]
    exact ceil_div_mul parts.length perChunk w hdiv'.2.1 hdiv'.2.2
  apply Array.ext
  · simp [hlen]
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn]
    have heq_ext : (concatParts parts).extract (i * bytesPerChunk40)
        (i * bytesPerChunk40 + bytesPerChunk40) =
        concatParts ((parts.toArray.extract (i * perChunk) (i * perChunk + perChunk)).toList) := by
      have h2 : i * bytesPerChunk40 + bytesPerChunk40 = (i * perChunk + perChunk) * w := by
        rw [Nat.add_mul, ← hdiv'.1, Nat.mul_assoc]
      have h1 : i * bytesPerChunk40 = (i * perChunk) * w := by
        rw [← hdiv'.1, Nat.mul_assoc]
      rw [h2, h1]
      exact concatParts_extract_uniform parts (i * perChunk) perChunk hparts_w
    rw [heq_ext]

/--
**Whole-element packing identity for wide integers (`uint128`, `uint256`, `Padded32`).**

Whole-element packing equals 32-byte `packBytes` plus `extendWord40` for `uint128` and `uint256`.
-/
theorem packBasic40_eq_padded32 {element : Desc} {values : List Value} {parts : List Bytes}
    {w : Nat}
    (hw : basicByteWidth element = .ok w) (wide : w = 16 ∨ w = 32)
    (encoded : serializeEach element values = .ok parts) :
    packBasic40 element values = .ok ((packBytes (concatParts parts)).map extendWord40) := by
  have hdiv : (bytesPerChunk40 / w) * w = bytesPerChunk ∧ 0 < bytesPerChunk40 / w ∧ 0 < w := by
    rcases wide with rfl | rfl <;> decide
  have hparts_w := (serializeEach_length_and_width hw encoded).2
  have hn : itemsPerChunk40 element = .ok (bytesPerChunk40 / w) := by
    simp [itemsPerChunk40, hw, bind, Except.bind, pure, Except.pure]
  unfold packBasic40
  rw [hn, encoded]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  have hnz : (bytesPerChunk40 / w == 0) = false := beq_false_of_ne (by omega)
  unfold packGroups40 packBytes
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  generalize hpc : bytesPerChunk40 / w = perChunk
  have hdiv' : perChunk * w = bytesPerChunk ∧ 0 < perChunk ∧ 0 < w := hpc ▸ hdiv
  have hlen : (parts.length + perChunk - 1) / perChunk =
      ((concatParts parts).size + bytesPerChunk - 1) / bytesPerChunk := by
    rw [concatParts_size_uniform hparts_w, ← hdiv'.1]
    exact ceil_div_mul parts.length perChunk w hdiv'.2.1 hdiv'.2.2
  apply Array.ext
  · simp [hlen]
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn, Array.getElem_map, extendWord40]
    have heq_ext : (concatParts parts).extract (i * bytesPerChunk)
        (i * bytesPerChunk + bytesPerChunk) =
        concatParts ((parts.toArray.extract (i * perChunk) (i * perChunk + perChunk)).toList) := by
      have h2 : i * bytesPerChunk + bytesPerChunk = (i * perChunk + perChunk) * w := by
        rw [Nat.add_mul, ← hdiv'.1, Nat.mul_assoc]
      have h1 : i * bytesPerChunk = (i * perChunk) * w := by
        rw [← hdiv'.1, Nat.mul_assoc]
      rw [h2, h1]
      exact concatParts_extract_uniform parts (i * perChunk) perChunk hparts_w
    rw [heq_ext, ByteArray.append_assoc]
    have hsz : (concatParts ((parts.toArray.extract (i * perChunk)
      (i * perChunk + perChunk)).toList)).size ≤
        bytesPerChunk := by
      rw [← heq_ext, ByteArray.size_extract]
      omega
    generalize concatParts ((parts.toArray.extract (i * perChunk)
      (i * perChunk + perChunk)).toList) =
      joined at hsz ⊢
    congr 1
    apply ByteArray.ext
    apply Array.ext
    · simp only [ByteArray.data_append, Array.size_append, Array.size_replicate,
        bytesPerChunk, bytesPerChunk40] at hsz ⊢
      omega
    · intro k hk1 hk2
      simp only [ByteArray.data_append]
      rw [Array.getElem_replicate]
      by_cases hlt : k < (Array.replicate (bytesPerChunk - joined.size) (0 : UInt8)).size
      · rw [Array.getElem_append_left hlt, Array.getElem_replicate]
      · rw [Array.getElem_append_right (by omega), Array.getElem_replicate]

/-- `packBasic40` is injective on admissible basic value lists of equal length. -/
theorem packBasic40_injective {element : Desc} {xs ys : List Value} {chunks : Array Bytes}
    (valid : element.wellFormed = .ok ()) (basic : element.isBasic = true)
    (counts : xs.length = ys.length)
    (xsFit : ∀ x ∈ xs, Fits element x) (ysFit : ∀ y ∈ ys, Fits element y)
    (first : packBasic40 element xs = .ok chunks)
    (second : packBasic40 element ys = .ok chunks) : xs = ys := by
  have hbw : ∃ w, basicByteWidth element = .ok w ∧ (w ≤ 8 ∨ w = 16 ∨ w = 32) := by
    cases element with
    | bool => exact ⟨1, rfl, Or.inl (by omega)⟩
    | uint u =>
      simp only [Desc.wellFormed] at valid
      split at valid
      · rename_i hu
        have hmem : u ∈ [1, 2, 4, 8, 16, 32] := by simpa using hu
        refine ⟨u, ?_, ?_⟩
        · simp [basicByteWidth, hmem]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · cases valid
    | _ => simp [Desc.isBasic] at basic
  obtain ⟨w, hw, hcases⟩ := hbw
  have hn : itemsPerChunk40 element = .ok (bytesPerChunk40 / w) := by
    simp [itemsPerChunk40, hw, bind, Except.bind, pure, Except.pure]
  have hserX : ∃ px, serializeEach element xs = .ok px := by
    unfold packBasic40 at first
    rw [hn] at first
    simp only [bind, Except.bind] at first
    cases hs : serializeEach element xs with
    | error _ => rw [hs] at first; cases first
    | ok px => exact ⟨px, rfl⟩
  have hserY : ∃ py, serializeEach element ys = .ok py := by
    unfold packBasic40 at second
    rw [hn] at second
    simp only [bind, Except.bind] at second
    cases hs : serializeEach element ys with
    | error _ => rw [hs] at second; cases second
    | ok py => exact ⟨py, rfl⟩
  obtain ⟨px, hpx⟩ := hserX
  obtain ⟨py, hpy⟩ := hserY
  obtain ⟨hlenX, hpx_w⟩ := serializeEach_length_and_width hw hpx
  obtain ⟨hlenY, hpy_w⟩ := serializeEach_length_and_width hw hpy
  have hcat_sz : (concatParts px).size = (concatParts py).size := by
    rw [concatParts_size_uniform hpx_w, concatParts_size_uniform hpy_w, hlenX, hlenY, counts]
  have hcat_eq : concatParts px = concatParts py := by
    rcases hcases with hsmall | hwide
    · rw [packBasic40_eq_dense hw hsmall hpx] at first
      rw [packBasic40_eq_dense hw hsmall hpy] at second
      have hpack : packBytes40 (concatParts px) = packBytes40 (concatParts py) :=
        Except.ok.inj (first.trans second.symm)
      exact packBytes40_injective hcat_sz hpack
    · rw [packBasic40_eq_padded32 hw hwide hpx] at first
      rw [packBasic40_eq_padded32 hw hwide hpy] at second
      have hmap : (packBytes (concatParts px)).map extendWord40 =
          (packBytes (concatParts py)).map extendWord40 :=
        Except.ok.inj (first.trans second.symm)
      have hpack : packBytes (concatParts px) = packBytes (concatParts py) := by
        apply Array.ext
        · have hsz := congrArg Array.size hmap
          simpa using hsz
        · intro i hi1 hi2
          have hi_eq : ((packBytes (concatParts px)).map extendWord40)[i]'(by simpa using hi1) =
              ((packBytes (concatParts py)).map extendWord40)[i]'(by simpa using hi2) := by
            congr 1
          simp only [Array.getElem_map] at hi_eq
          exact extendWord40_injective
            (by rw [packBytes_chunk_size _ i hi1, packBytes_chunk_size _ i hi2]) hi_eq
      exact packBytes_injective hcat_sz hpack
  have hfixed : element.fixedSize = some w := by
    cases element with
    | bool => cases hw; rfl
    | uint u =>
      simp only [basicByteWidth, List.mem_cons, List.not_mem_nil, or_false] at hw
      split at hw
      · cases hw; rfl
      · cases hw
    | _ => cases hw
  have hssz : Ssz.concatParts px = Ssz.concatParts py := by
    have hfold_eq : ∀ ps : List Bytes, concatParts ps = Ssz.concatParts ps := by
      intro ps
      simpa [concatParts] using fold_parts_eq_concat ps .empty
    rw [← hfold_eq px, ← hfold_eq py]
    exact hcat_eq
  exact serializeEach_concat_injective valid hfixed counts xsFit ysFit hpx hpy hssz

end EthLib.Serialization.Ssz.Eip8526
