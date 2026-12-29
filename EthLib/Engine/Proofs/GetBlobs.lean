module

public import EthLib.Base.Proofs.MapM
public import EthLib.Engine.GetBlobs
public import EthLib.Engine.Proofs.Json
public import EthLib.Execution.Network.Cells
import EthLib.Base.Proofs.Toolchain.JsonBasic
import EthLib.Execution.Proofs.Rpc.Json

/-!
# Proofs: `engine_getBlobs`, versions 1 to 4

A request is too large exactly when it names more hashes than the pool takes.

Each answer that is a list has one entry per requested hash, in order.

Each entry is read from the pool for the version of the method.

Version 4 selects the cells that its bitarray sets.

Each answer reads only the serving flag, the limit and the lookups of the requested hashes.

The parameters and each answer read back from their JSON.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Cryptography.Kzg
open EthLib.Cryptography.Kzg.Constants
open EthLib.Serialization.JsonRpc (CaseFoldsTo)

/-! ## The bitarray -/

/-- Cell `i` is selected exactly when bit `i mod 8` of byte `i / 8` of the bitarray is set. -/
@[simp] theorem mem_selectedCells (bits : CellBitarray) (i : Fin CELLS_PER_EXT_BLOB) :
    i ∈ selectedCells bits ↔
      (bits.toArray[i.val / 8]?.getD 0 >>> UInt8.ofNat (i.val % 8)) &&& 1 = 1 := by
  have byteInBounds : i.val / 8 < CELL_BITARRAY_BYTES := by
    have : i.val < 128 := i.isLt
    change i.val / 8 < 16
    omega
  have arrayByteInBounds : i.val / 8 < bits.toArray.size := by simpa using byteInBounds
  simp [selectedCells, Array.getElem?_eq_getElem arrayByteInBounds]

/-- The selected cell indices strictly increase. -/
theorem selectedCells_sorted (bits : CellBitarray) :
    (selectedCells bits).Pairwise (· < ·) := by
  unfold selectedCells
  exact (List.pairwise_lt_finRange CELLS_PER_EXT_BLOB).filter _

/-- The cells that a bitarray selects are the indices it marks, read as an eth/72 cell bitmap. -/
theorem map_val_selectedCells (bits : CellBitarray) :
    (selectedCells bits).map (·.val) = Execution.Network.CellMask.indices bits := by
  have hr : (List.finRange CELLS_PER_EXT_BLOB).map (·.val) = List.range CELLS_PER_EXT_BLOB :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  unfold selectedCells Execution.Network.CellMask.indices
  rw [show Execution.Network.CELL_INDICES = CELLS_PER_EXT_BLOB from rfl, ← hr, List.filter_map,
    List.map_inj_left.mpr (fun _ _ => rfl)]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro i _
  have hi : i.val / 8 < 16 := by have := i.isLt; change i.val < 128 at this; omega
  simp [Execution.Network.CellMask.has, hi, Nat.toUInt8]
  rfl

/-! ## The request limit -/

/-- A request of at most 128 hashes is never too large. -/
theorem checkRequestSize_eq_ok_of_length_le (pool : BlobPool) (hashes : List VersionedHash)
    (h : hashes.length ≤ MIN_BLOBS_REQUEST_LIMIT) :
    checkRequestSize pool.maxRequest hashes.length = .ok () :=
  (checkRequestSize_eq_ok_iff _ _).2 (Nat.le_trans h pool.le_maxRequest)

private theorem checkRequestSize_map_eq_ok_iff {α : Type} {maxRequest count : Nat}
    {f : Unit → α} {r : α} :
    (checkRequestSize maxRequest count).map f = .ok r ↔
      count ≤ maxRequest ∧ f () = r := by
  by_cases fits : count ≤ maxRequest
  · rw [(checkRequestSize_eq_ok_iff _ _).mpr fits]
    simp [Except.map, fits]
  · have tooLarge :
        checkRequestSize maxRequest count = .error (.tooLargeRequest count maxRequest) :=
      (checkRequestSize_eq_error_iff _ _ _).mpr ⟨Nat.not_le.mp fits, rfl⟩
    rw [tooLarge]
    simp [Except.map, fits]

/-! ## The entries of a pooled blob -/

namespace PooledBlob

/-- The blob and blob proof of version 1 are those that the pool holds. -/
theorem toV1_eq_some_iff (p : PooledBlob) (x : BlobAndProofV1) :
    p.toV1 = some x ↔ p.blob = some x.blob ∧ p.blobProof = some x.proof := by
  rcases x with ⟨b, q⟩
  cases hb : p.blob <;> cases hq : p.blobProof <;> simp [toV1, hb, hq, bind, Option.bind]

/-- The cell proofs exist exactly when the pool holds every cell. -/
theorem cellProofs_isSome_iff (p : PooledBlob) :
    p.cellProofs.isSome ↔ ∀ i : Fin CELLS_PER_EXT_BLOB, (p.cells[i]).isSome := by
  unfold cellProofs
  split
  · rename_i h; simp only [Option.isSome_some, true_iff]; exact h
  · rename_i h; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact h

/-- Each cell proof is the proof that the pool holds with that cell. -/
theorem map_snd_cells_getElem_of_cellProofs (p : PooledBlob)
    (proofs : Vector KZGProof CELLS_PER_EXT_BLOB) (h : p.cellProofs = some proofs)
    (i : Fin CELLS_PER_EXT_BLOB) : (p.cells[i]).map Prod.snd = some proofs[i] := by
  unfold cellProofs at h
  split at h
  · rename_i hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hs i)
    rw [← Option.some_inj.1 h]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn] at hc ⊢
    simp only [hc, Option.get_some, Option.map_some]
  · exact absurd h (by simp)

/-- Version 2 holds the pool's blob and the proof of each of its cells. -/
theorem toV2_eq_some_iff (p : PooledBlob) (x : BlobAndProofV2) :
    p.toV2 = some x ↔ p.blob = some x.blob ∧ p.cellProofs = some x.proofs := by
  rcases x with ⟨b, q⟩
  cases hb : p.blob <;> cases hq : p.cellProofs <;> simp [toV2, hb, hq, bind, Option.bind]

/-- Version 2 is absent exactly when the pool lacks the blob or one of its cells. -/
theorem toV2_eq_none_iff (p : PooledBlob) :
    p.toV2 = none ↔ p.blob = none ∨ ∃ i : Fin CELLS_PER_EXT_BLOB, p.cells[i] = none := by
  have := cellProofs_isSome_iff p
  cases hb : p.blob <;> cases hq : p.cellProofs <;>
    simp_all [toV2, bind, Option.bind, Option.isSome_iff_ne_none]

/-- The cells of version 4 are those at the selected indices, in turn, each with its proof. -/
theorem getElem?_cellsAt (p : PooledBlob) (indices : List (Fin CELLS_PER_EXT_BLOB)) (k : Nat) :
    (p.cellsAt indices)[k]? = indices[k]?.map fun i => p.cells[i] := by
  simp [cellsAt]

/-- Version 4 answers the cells at the indices exactly when the pool holds a cell of the blob. -/
theorem toCellsAndProofsV1_eq_some_iff (p : PooledBlob) (indices : List (Fin CELLS_PER_EXT_BLOB))
    (x : BlobCellsAndProofsV1) :
    p.toCellsAndProofsV1 indices = some x ↔ p.holdsAnyCell = true ∧ x.cells =
        p.cellsAt indices := by
  rcases x with ⟨cells⟩
  unfold toCellsAndProofsV1
  by_cases hh : p.holdsAnyCell = true
  · simp only [hh, ↓reduceIte, Option.some.injEq, BlobCellsAndProofsV1.mk.injEq, true_and]
    exact eq_comm
  · simp only [Bool.not_eq_true] at hh
    simp [hh]

/-- Version 4 is absent exactly when the pool holds none of the cells of the blob. -/
theorem toCellsAndProofsV1_eq_none_iff (p : PooledBlob) (indices : List (Fin CELLS_PER_EXT_BLOB)) :
    p.toCellsAndProofsV1 indices = none ↔ p.holdsAnyCell = false := by
  unfold toCellsAndProofsV1
  cases p.holdsAnyCell <;> simp

/-! ### Availability witnesses -/

/-- Some pooled blob answers in version 1 but not in versions 2 to 4.

It holds a blob and its blob proof, and no cell. -/
theorem exists_toV1_only :
    ∃ p : PooledBlob,
      p.toV1.isSome ∧ p.toV2 = none ∧ ∀ indices, p.toCellsAndProofsV1 indices = none := by
  let p : PooledBlob :=
    ⟨some (Vector.replicate _ 0), some ⟨Vector.replicate 48 0⟩, Vector.replicate _ none⟩
  refine ⟨p, rfl, (toV2_eq_none_iff p).mpr (.inr ⟨⟨0, by decide⟩, rfl⟩), fun indices => ?_⟩
  exact (toCellsAndProofsV1_eq_none_iff p indices).mpr (by dsimp only [p]; decide)

/-- Some pooled blob answers in version 4 but not in versions 1 to 3: cells only, no blob. -/
theorem exists_toCellsAndProofsV1_only :
    ∃ p : PooledBlob,
      (∀ indices, (p.toCellsAndProofsV1 indices).isSome) ∧ p.toV1 = none ∧ p.toV2 = none := by
  let p : PooledBlob :=
    ⟨none, none, Vector.replicate _ (some (Vector.replicate _ 0, ⟨Vector.replicate 48 0⟩))⟩
  have holds : p.holdsAnyCell = true := by dsimp only [p]; decide
  exact ⟨p, fun indices => by simp [toCellsAndProofsV1, holds], rfl, rfl⟩

/-- Some pooled blob answers in versions 2 and 3 but not in version 1: all cells, no blob proof. -/
theorem exists_toV2_isSome_toV1_eq_none :
    ∃ p : PooledBlob, p.toV2.isSome ∧ p.toV1 = none := by
  refine ⟨⟨some (Vector.replicate _ 0), none,
    Vector.replicate _ (some (Vector.replicate _ 0, ⟨Vector.replicate 48 0⟩))⟩, ?_, rfl⟩
  simp [toV2, cellProofs]

end PooledBlob

/-! ## Version 1 -/

/-- From Fusaka, version 1 is an unsupported fork. -/
theorem getBlobsV1_of_fusaka (pool : BlobPool) {fork : Fork} (hashes : List VersionedHash)
    (h : .fusaka ≤ fork) : getBlobsV1 pool fork hashes = .error (.unsupportedFork (some fork)) := by
  simp [getBlobsV1, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Before Fusaka, version 1 answers each hash in turn, or fails on a too large request. -/
theorem getBlobsV1_of_lt_fusaka (pool : BlobPool) {fork : Fork} (hashes : List VersionedHash)
    (h : fork < .fusaka) :
    getBlobsV1 pool fork hashes = (checkRequestSize pool.maxRequest hashes.length).map fun _ =>
      hashes.map fun h => if pool.serving then (pool.lookup h).bind PooledBlob.toV1 else none := by
  have : ¬ .fusaka ≤ fork := Nat.not_le.2 h
  cases hc : checkRequestSize pool.maxRequest hashes.length <;>
    simp [getBlobsV1, this, hc, bind, Except.bind, pure, Except.pure, Except.map]

/-- An answer of version 1 has one entry per requested hash. -/
theorem getBlobsV1_length {pool : BlobPool} {fork : Fork} {hashes : List VersionedHash}
    {r : List (Option BlobAndProofV1)} (h : getBlobsV1 pool fork hashes = .ok r) :
    r.length = hashes.length := by
  by_cases hf : .fusaka ≤ fork
  · rw [getBlobsV1_of_fusaka pool hashes hf] at h; cases h
  · rw [getBlobsV1_of_lt_fusaka pool hashes (Nat.not_le.1 hf)] at h
    cases hc : checkRequestSize pool.maxRequest hashes.length <;> simp_all [Except.map]
    subst h; simp

/-- Each entry of version 1 is the blob and blob proof that the pool holds for its hash. -/
theorem getBlobsV1_getElem? {pool : BlobPool} {fork : Fork} {hashes : List VersionedHash}
    {r : List (Option BlobAndProofV1)} (h : getBlobsV1 pool fork hashes = .ok r) (i : Nat) :
    r[i]? = hashes[i]?.map fun h =>
      if pool.serving then (pool.lookup h).bind PooledBlob.toV1 else none := by
  by_cases hf : .fusaka ≤ fork
  · rw [getBlobsV1_of_fusaka pool hashes hf] at h; cases h
  · rw [getBlobsV1_of_lt_fusaka pool hashes (Nat.not_le.1 hf)] at h
    cases hc : checkRequestSize pool.maxRequest hashes.length <;> simp_all [Except.map]
    subst h; simp

/-- Every entry of a successful version 1 answer is `null` when the pool does not serve. -/
theorem getBlobsV1_forall_eq_none_of_serving_eq_false {pool : BlobPool} {fork : Fork}
    {hashes : List VersionedHash} {r : List (Option BlobAndProofV1)}
    (h : getBlobsV1 pool fork hashes = .ok r) (notServing : pool.serving = false) :
    ∀ x ∈ r, x = none := by
  by_cases fusaka : .fusaka ≤ fork
  · rw [getBlobsV1_of_fusaka pool hashes fusaka] at h
    cases h
  · rw [getBlobsV1_of_lt_fusaka pool hashes (Nat.not_le.mp fusaka),
      checkRequestSize_map_eq_ok_iff] at h
    rw [← h.2]
    simp [notServing]

/-- An entry of version 1 that is not `null` holds the pool's blob and blob proof for its hash. -/
theorem getBlobsV1_lookup_of_getElem? {pool : BlobPool} {fork : Fork} {hashes : List VersionedHash}
    {r : List (Option BlobAndProofV1)} (h : getBlobsV1 pool fork hashes = .ok r) {i : Nat}
    {x : BlobAndProofV1} (hx : r[i]? = some (some x)) :
    ∃ hash p, hashes[i]? = some hash ∧ pool.lookup hash = some p ∧
      p.blob = some x.blob ∧ p.blobProof = some x.proof := by
  rw [getBlobsV1_getElem? h] at hx
  cases hh : hashes[i]? with
  | none => simp [hh] at hx
  | some hash =>
    simp only [hh, Option.map_some, Option.some.injEq] at hx
    split at hx
    · cases hp : pool.lookup hash with
      | none => simp [hp] at hx
      | some p =>
        simp only [hp, Option.bind_some] at hx
        exact ⟨hash, p, rfl, hp, (PooledBlob.toV1_eq_some_iff p x).1 hx⟩
    · cases hx

/-! ## Version 2 -/

/-- After the size check, version 2 maps each hash to its blob and cell proofs, if the pool serves.
-/
theorem getBlobsV2_eq (pool : BlobPool) (hashes : List VersionedHash) :
    getBlobsV2 pool hashes = (checkRequestSize pool.maxRequest hashes.length).map fun _ =>
      if pool.serving then hashes.mapM fun h => (pool.lookup h).bind PooledBlob.toV2
      else none := by
  cases hc : checkRequestSize pool.maxRequest hashes.length <;>
    cases hs : pool.serving <;>
      simp [getBlobsV2, hc, hs, bind, Except.bind, pure, Except.pure, Except.map]

/-- The list answer of version 2 is the pool's blob and cell proofs for each hash in turn. -/
theorem getBlobsV2_eq_some {pool : BlobPool} {hashes : List VersionedHash}
    {l : List BlobAndProofV2} (h : getBlobsV2 pool hashes = .ok (some l)) :
    pool.serving = true ∧ hashes.mapM (fun h => (pool.lookup h).bind PooledBlob.toV2) = some l := by
  rw [getBlobsV2_eq] at h
  cases hc : checkRequestSize pool.maxRequest hashes.length <;> simp only [hc, Except.map] at h
  · cases h
  · injection h with h
    split at h
    · exact ⟨by assumption, h⟩
    · cases h

/-- A list answer of version 2 has one entry per requested hash. -/
theorem getBlobsV2_length {pool : BlobPool} {hashes : List VersionedHash}
    {l : List BlobAndProofV2} (h : getBlobsV2 pool hashes = .ok (some l)) :
    l.length = hashes.length :=
  mapM_some_length (getBlobsV2_eq_some h).2

/-- Each entry of a list answer of version 2 is the pool's blob and cell proofs for its hash. -/
theorem getBlobsV2_getElem? {pool : BlobPool} {hashes : List VersionedHash}
    {l : List BlobAndProofV2} (h : getBlobsV2 pool hashes = .ok (some l)) (i : Nat) :
    l[i]? = (hashes[i]?).bind fun h => (pool.lookup h).bind PooledBlob.toV2 :=
  mapM_some_getElem? (getBlobsV2_eq_some h).2 i

/-- Version 2 answers a list exactly when the pool serves and holds each blob with all cell proofs.

This holds for every request that is not too large. -/
theorem getBlobsV2_isSome_iff {pool : BlobPool} {hashes : List VersionedHash}
    {r : Option (List BlobAndProofV2)} (h : getBlobsV2 pool hashes = .ok r) :
    r.isSome ↔ pool.serving = true ∧
      ∀ hash ∈ hashes, ∃ p, pool.lookup hash = some p ∧ p.toV2.isSome := by
  rw [getBlobsV2_eq] at h
  cases hc : checkRequestSize pool.maxRequest hashes.length <;> simp only [hc, Except.map] at h
  · cases h
  · injection h with h
    subst h
    cases hs : pool.serving
    · simp
    · simp only [ite_true, true_and, isSome_mapM_iff]
      refine forall₂_congr fun hash _ => ?_
      cases pool.lookup hash <;> simp

/-- Version 2 answers `null` exactly when the request fits and cannot be answered in full.

Either the pool does not serve, or it lacks a requested blob with all its cell proofs. -/
theorem getBlobsV2_eq_ok_none_iff {pool : BlobPool} {hashes : List VersionedHash} :
    getBlobsV2 pool hashes = .ok none ↔
      hashes.length ≤ pool.maxRequest ∧
        (pool.serving = false ∨
          ∃ hash ∈ hashes, (pool.lookup hash).bind PooledBlob.toV2 = none) := by
  rw [getBlobsV2_eq, checkRequestSize_map_eq_ok_iff]
  apply and_congr_right
  intro _
  cases pool.serving with
  | false => simp
  | true =>
    simp only [ite_true, Bool.true_eq_false, false_or]
    rw [← Option.not_isSome_iff_eq_none, isSome_mapM_iff]
    simp

/-! ## Version 3 -/

/-- Version 3 answers each hash in turn when the pool serves, after the size check. -/
theorem getBlobsV3_eq (pool : BlobPool) (hashes : List VersionedHash) :
    getBlobsV3 pool hashes = (checkRequestSize pool.maxRequest hashes.length).map fun _ =>
      if pool.serving then some (hashes.map fun h => (pool.lookup h).bind PooledBlob.toV2)
      else none := by
  cases hc : checkRequestSize pool.maxRequest hashes.length <;>
    cases hs : pool.serving <;>
      simp [getBlobsV3, hc, hs, bind, Except.bind, pure, Except.pure, Except.map]

/-- A list answer of version 3 comes exactly when the pool serves, for a request not too large. -/
theorem getBlobsV3_isSome_iff {pool : BlobPool} {hashes : List VersionedHash}
    {r : Option (List (Option BlobAndProofV2))} (h : getBlobsV3 pool hashes = .ok r) :
    r.isSome ↔ pool.serving = true := by
  rw [getBlobsV3_eq] at h
  cases hc : checkRequestSize pool.maxRequest hashes.length <;> simp only [hc, Except.map] at h
  · cases h
  · injection h with h
    subst h
    cases hs : pool.serving <;> simp

/-- Version 3 answers `null` exactly when the request fits and the pool does not serve. -/
theorem getBlobsV3_eq_ok_none_iff {pool : BlobPool} {hashes : List VersionedHash} :
    getBlobsV3 pool hashes = .ok none ↔
      hashes.length ≤ pool.maxRequest ∧ pool.serving = false := by
  rw [getBlobsV3_eq, checkRequestSize_map_eq_ok_iff]
  cases pool.serving <;> simp

/-- The list answer of version 3 is the pool's blob and cell proofs for each hash, or `null`. -/
theorem getBlobsV3_eq_some {pool : BlobPool} {hashes : List VersionedHash}
    {l : List (Option BlobAndProofV2)} (h : getBlobsV3 pool hashes = .ok (some l)) :
    l = hashes.map fun h => (pool.lookup h).bind PooledBlob.toV2 := by
  rw [getBlobsV3_eq] at h
  cases hc : checkRequestSize pool.maxRequest hashes.length <;> simp only [hc, Except.map] at h
  · cases h
  · injection h with h
    split at h
    · cases h; rfl
    · cases h

/-- A list answer of version 3 has one entry per requested hash. -/
theorem getBlobsV3_length {pool : BlobPool} {hashes : List VersionedHash}
    {l : List (Option BlobAndProofV2)} (h : getBlobsV3 pool hashes = .ok (some l)) :
    l.length = hashes.length := by
  simp [getBlobsV3_eq_some h]

/-- A list answer of version 2 is also the list answer of version 3, with each entry present. -/
theorem getBlobsV3_eq_ok_map_some_of_getBlobsV2 {pool : BlobPool} {hashes : List VersionedHash}
    {l : List BlobAndProofV2} (h : getBlobsV2 pool hashes = .ok (some l)) :
    getBlobsV3 pool hashes = .ok (some (l.map some)) := by
  obtain ⟨serving, mapped⟩ := getBlobsV2_eq_some h
  rw [getBlobsV2_eq, checkRequestSize_map_eq_ok_iff] at h
  rw [getBlobsV3_eq, checkRequestSize_map_eq_ok_iff]
  refine ⟨h.1, ?_⟩
  simp only [serving, ↓reduceIte]
  apply congrArg some
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map, mapM_some_getElem? mapped]
  cases hi : hashes[i]? with
  | none => rfl
  | some hash =>
    have avail : ((pool.lookup hash).bind PooledBlob.toV2).isSome :=
      (isSome_mapM_iff.mp (by rw [mapped]; rfl)) hash (List.mem_of_getElem? hi)
    obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp avail
    simp [hentry]

/-- Version 2 answers a list exactly when version 3 answers a list with every entry present. -/
theorem getBlobsV2_exists_eq_ok_some_iff_getBlobsV3 {pool : BlobPool}
    {hashes : List VersionedHash} :
    (∃ l, getBlobsV2 pool hashes = .ok (some l)) ↔
      ∃ l, getBlobsV3 pool hashes = .ok (some l) ∧ ∀ x ∈ l, x.isSome := by
  constructor
  · rintro ⟨l, h⟩
    refine ⟨l.map some, getBlobsV3_eq_ok_map_some_of_getBlobsV2 h, ?_⟩
    intro x member
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
    rfl
  · rintro ⟨l, h, complete⟩
    have serving := (getBlobsV3_isSome_iff h).mp rfl
    rw [getBlobsV3_eq_some h] at complete
    rw [getBlobsV3_eq, checkRequestSize_map_eq_ok_iff] at h
    have available : ∀ hash ∈ hashes, ((pool.lookup hash).bind PooledBlob.toV2).isSome :=
      fun hash member => complete _ (List.mem_map.mpr ⟨hash, member, rfl⟩)
    obtain ⟨entries, mapped⟩ := Option.isSome_iff_exists.mp (isSome_mapM_iff.mpr available)
    refine ⟨entries, ?_⟩
    rw [getBlobsV2_eq, checkRequestSize_map_eq_ok_iff]
    refine ⟨h.1, ?_⟩
    rw [serving]
    exact mapped

/-! ## Version 4 -/

/-- Version 4 answers each hash in turn when the pool serves, after the size check. -/
theorem getBlobsV4_eq (pool : BlobPool) (hashes : List VersionedHash) (bits : CellBitarray) :
    getBlobsV4 pool hashes bits = (checkRequestSize pool.maxRequest hashes.length).map fun _ =>
      if pool.serving then
        some (hashes.map fun h => (pool.lookup h).bind (·.toCellsAndProofsV1 (selectedCells bits)))
      else none := by
  cases hc : checkRequestSize pool.maxRequest hashes.length <;>
    cases hs : pool.serving <;>
      simp [getBlobsV4, hc, hs, bind, Except.bind, pure, Except.pure, Except.map]

/-- A list answer of version 4 comes exactly when the pool serves, for a request not too large. -/
theorem getBlobsV4_isSome_iff {pool : BlobPool} {hashes : List VersionedHash} {bits : CellBitarray}
    {r : Option (List (Option BlobCellsAndProofsV1))}
    (h : getBlobsV4 pool hashes bits = .ok r) : r.isSome ↔ pool.serving = true := by
  rw [getBlobsV4_eq] at h
  cases hc : checkRequestSize pool.maxRequest hashes.length <;> simp only [hc, Except.map] at h
  · cases h
  · injection h with h
    subst h
    cases hs : pool.serving <;> simp

/-- Version 4 answers `null` exactly when the request fits and the pool does not serve. -/
theorem getBlobsV4_eq_ok_none_iff {pool : BlobPool} {hashes : List VersionedHash}
    {bits : CellBitarray} :
    getBlobsV4 pool hashes bits = .ok none ↔
      hashes.length ≤ pool.maxRequest ∧ pool.serving = false := by
  rw [getBlobsV4_eq, checkRequestSize_map_eq_ok_iff]
  cases pool.serving <;> simp

/-- The list answer of version 4 is, for each hash, the selected cells of what the pool holds.

An entry is `null` when the pool holds no cell of that blob. -/
theorem getBlobsV4_eq_some {pool : BlobPool} {hashes : List VersionedHash} {bits : CellBitarray}
    {l : List (Option BlobCellsAndProofsV1)}
    (h : getBlobsV4 pool hashes bits = .ok (some l)) :
    l = hashes.map fun h => (pool.lookup h).bind (·.toCellsAndProofsV1 (selectedCells bits)) := by
  rw [getBlobsV4_eq] at h
  cases hc : checkRequestSize pool.maxRequest hashes.length <;> simp only [hc, Except.map] at h
  · cases h
  · injection h with h
    split at h
    · cases h; rfl
    · cases h

/-- A list answer of version 4 is `null` exactly where the pool holds no cell of the blob.

So the entries that are `null` do not depend on the cells that the bitarray selects. -/
theorem getBlobsV4_map_isSome {pool : BlobPool} {hashes : List VersionedHash}
    {bits : CellBitarray} {l : List (Option BlobCellsAndProofsV1)}
    (h : getBlobsV4 pool hashes bits = .ok (some l)) :
    l.map Option.isSome = hashes.map fun hash => (pool.lookup hash).any (·.holdsAnyCell) := by
  rw [getBlobsV4_eq_some h, List.map_map]
  refine List.map_congr_left fun hash _ => ?_
  simp only [Function.comp_apply]
  cases pool.lookup hash with
  | none => rfl
  | some p => cases hp : p.holdsAnyCell <;> simp [PooledBlob.toCellsAndProofsV1, hp]

/-- A list answer of version 4 has one entry per requested hash. -/
theorem getBlobsV4_length {pool : BlobPool} {hashes : List VersionedHash} {bits : CellBitarray}
    {l : List (Option BlobCellsAndProofsV1)}
    (h : getBlobsV4 pool hashes bits = .ok (some l)) : l.length = hashes.length := by
  simp [getBlobsV4_eq_some h]

/-! ## Shared request cases -/

/-- Version 2 fails with a too large request when it names more hashes than the pool takes. -/
theorem getBlobsV2_of_maxRequest_lt {pool : BlobPool} {hashes : List VersionedHash}
    (h : pool.maxRequest < hashes.length) :
    getBlobsV2 pool hashes = .error (.tooLargeRequest hashes.length pool.maxRequest) := by
  have check := (checkRequestSize_eq_error_iff pool.maxRequest hashes.length _).mpr ⟨h, rfl⟩
  simp only [getBlobsV2_eq, check, Except.map]

/-- Version 3 fails with a too large request when it names more hashes than the pool takes. -/
theorem getBlobsV3_of_maxRequest_lt {pool : BlobPool} {hashes : List VersionedHash}
    (h : pool.maxRequest < hashes.length) :
    getBlobsV3 pool hashes = .error (.tooLargeRequest hashes.length pool.maxRequest) := by
  have check := (checkRequestSize_eq_error_iff pool.maxRequest hashes.length _).mpr ⟨h, rfl⟩
  simp only [getBlobsV3_eq, check, Except.map]

/-- Version 4 fails with a too large request when it names more hashes than the pool takes. -/
theorem getBlobsV4_of_maxRequest_lt {pool : BlobPool} {hashes : List VersionedHash}
    {bits : CellBitarray} (h : pool.maxRequest < hashes.length) :
    getBlobsV4 pool hashes bits = .error (.tooLargeRequest hashes.length pool.maxRequest) := by
  have check := (checkRequestSize_eq_error_iff pool.maxRequest hashes.length _).mpr ⟨h, rfl⟩
  simp only [getBlobsV4_eq, check, Except.map]

/-- Version 2 answers an empty request with an empty list if the pool serves, else `null`. -/
theorem getBlobsV2_nil (pool : BlobPool) :
    getBlobsV2 pool [] = .ok (if pool.serving then some [] else none) := by
  have check := checkRequestSize_eq_ok_of_length_le pool [] (Nat.zero_le _)
  simp only [getBlobsV2_eq, check, Except.map, List.mapM_nil, pure]

/-- Version 3 answers an empty request with an empty list if the pool serves, else `null`. -/
theorem getBlobsV3_nil (pool : BlobPool) :
    getBlobsV3 pool [] = .ok (if pool.serving then some [] else none) := by
  have check := checkRequestSize_eq_ok_of_length_le pool [] (Nat.zero_le _)
  simp only [getBlobsV3_eq, check, Except.map, List.map_nil]

/-- Version 4 answers an empty request with an empty list if the pool serves, else `null`. -/
theorem getBlobsV4_nil (pool : BlobPool) (bits : CellBitarray) :
    getBlobsV4 pool [] bits = .ok (if pool.serving then some [] else none) := by
  have check := checkRequestSize_eq_ok_of_length_le pool [] (Nat.zero_le _)
  simp only [getBlobsV4_eq, check, Except.map, List.map_nil]

/-! ## Dependence on the pool -/

/-- Version 1 answers two requests alike on two pools that serve alike and take as many hashes.

The pools must look up the hashes of the two requests alike, in order. -/
theorem getBlobsV1_congr {pool pool' : BlobPool} {fork : Fork}
    {hashes hashes' : List VersionedHash} (serving : pool.serving = pool'.serving)
    (maxRequest : pool.maxRequest = pool'.maxRequest)
    (h : hashes.map pool.lookup = hashes'.map pool'.lookup) :
    getBlobsV1 pool fork hashes = getBlobsV1 pool' fork hashes' := by
  by_cases hf : .fusaka ≤ fork
  · rw [getBlobsV1_of_fusaka pool hashes hf, getBlobsV1_of_fusaka pool' hashes' hf]
  · have hlen : hashes.length = hashes'.length := by
      simpa only [List.length_map] using congrArg List.length h
    have entries := congrArg (List.map fun entry =>
      if pool.serving then entry.bind PooledBlob.toV1 else none) h
    simp only [List.map_map, Function.comp_def] at entries
    rw [getBlobsV1_of_lt_fusaka pool hashes (Nat.not_le.1 hf),
      getBlobsV1_of_lt_fusaka pool' hashes' (Nat.not_le.1 hf), hlen, maxRequest, entries,
      serving]

/-- Version 2 answers two requests alike on two pools that serve alike and take as many hashes.

The pools must look up the hashes of the two requests alike, in order. -/
theorem getBlobsV2_congr {pool pool' : BlobPool} {hashes hashes' : List VersionedHash}
    (serving : pool.serving = pool'.serving) (maxRequest : pool.maxRequest = pool'.maxRequest)
    (h : hashes.map pool.lookup = hashes'.map pool'.lookup) :
    getBlobsV2 pool hashes = getBlobsV2 pool' hashes' := by
  have hlen : hashes.length = hashes'.length := by
    simpa only [List.length_map] using congrArg List.length h
  have entries := congrArg (List.mapM (·.bind PooledBlob.toV2)) h
  simp only [List.mapM_map, Function.comp_def] at entries
  rw [getBlobsV2_eq, getBlobsV2_eq, hlen, maxRequest, serving, entries]

/-- Version 3 answers two requests alike on two pools that serve alike and take as many hashes.

The pools must look up the hashes of the two requests alike, in order. -/
theorem getBlobsV3_congr {pool pool' : BlobPool} {hashes hashes' : List VersionedHash}
    (serving : pool.serving = pool'.serving) (maxRequest : pool.maxRequest = pool'.maxRequest)
    (h : hashes.map pool.lookup = hashes'.map pool'.lookup) :
    getBlobsV3 pool hashes = getBlobsV3 pool' hashes' := by
  have hlen : hashes.length = hashes'.length := by
    simpa only [List.length_map] using congrArg List.length h
  have entries := congrArg (List.map (·.bind PooledBlob.toV2)) h
  simp only [List.map_map, Function.comp_def] at entries
  rw [getBlobsV3_eq, getBlobsV3_eq, hlen, maxRequest, serving, entries]

/-- Version 4 answers two requests alike on two pools that serve alike and take as many hashes.

The pools must look up the hashes of the two requests alike, in order. -/
theorem getBlobsV4_congr {pool pool' : BlobPool} {hashes hashes' : List VersionedHash}
    (bits : CellBitarray) (serving : pool.serving = pool'.serving)
    (maxRequest : pool.maxRequest = pool'.maxRequest)
    (h : hashes.map pool.lookup = hashes'.map pool'.lookup) :
    getBlobsV4 pool hashes bits = getBlobsV4 pool' hashes' bits := by
  have hlen : hashes.length = hashes'.length := by
    simpa only [List.length_map] using congrArg List.length h
  have entries := congrArg (List.map (·.bind (·.toCellsAndProofsV1 (selectedCells bits)))) h
  simp only [List.map_map, Function.comp_def] at entries
  rw [getBlobsV4_eq, getBlobsV4_eq, hlen, maxRequest, serving, entries]

/-! ## The parameters as JSON -/

/-- A JSON value reads as the parameters of a version exactly when it is the array below.

Its hex digits may be in either case, as the Engine API reads them. -/
theorem getBlobsParams_eq_ok_iff {version : Nat} {params : Lean.Json} {hashes : List VersionedHash}
    -- A bitarray of cell indices, or none.
    {bits : Option CellBitarray} :
    -- The value reads as `hashes` and `bits` exactly when the parts below hold.
    getBlobsParams version params =
      .ok { versionedHashes := hashes, indicesBitarray := bits } ↔
      -- The version is less than 4, and no bitarray is returned.
      version < 4 ∧ bits = none ∧
          -- The value holds one item `hs`.
          (∃ hs, params = .arr #[hs] ∧
            -- That item is an array of one value per hash, in order.
            ∃ items : List Lean.Json, hs = .arr items.toArray ∧
              -- Each is `0x` and 64 hex digits in either case, whose lowercase forms encode a hash.
              List.Forall₂ (fun i h => CaseFoldsTo i (.str (hexString h.bytes.toList))) items
                hashes) ∨
        -- Or the version is at least 4, and a bitarray `b` is returned.
        4 ≤ version ∧ ∃ b, bits = some b ∧
          -- The value holds two items: `hs`, then `bj`.
          ∃ hs bj, params = .arr #[hs, bj] ∧
            -- The item `hs` is an array of the hashes, written as above.
            (∃ items : List Lean.Json, hs = .arr items.toArray ∧
              List.Forall₂ (fun i h => CaseFoldsTo i (.str (hexString h.bytes.toList))) items
                hashes) ∧
            -- The item `bj` is `0x` and 32 digits in either case, whose lowercase forms encode `b`.
            CaseFoldsTo bj (.str (hexString b.toList)) := by
  simp only [← Execution.Rpc.array_versionedHash_true_eq_ok_iff (what := "hashes")
      (w := "versioned hash"),
    ← Serialization.JsonRpc.fixedBytes_true_eq_ok_iff (what := "indices_bitarray")
      (n := CELL_BITARRAY_BYTES)]
  have count : decide (getBlobsParamCount version = 2) = decide (4 ≤ version) := by
    unfold getBlobsParamCount
    by_cases hv : 4 ≤ version <;> simp [hv]
  cases params with
  | arr items =>
    obtain ⟨xs⟩ := items
    simp only [getBlobsParams, Serialization.JsonRpc.paramsArray, count]
    by_cases hv : 4 ≤ version
    · simp only [hv, decide_true, Nat.not_lt.mpr hv, false_and, false_or, true_and]
      match xs with
      | [] => simp [bind, Except.bind, pure, Except.pure]
      | [_] => simp [bind, Except.bind, pure, Except.pure]
      | [h, b] =>
        simp only [Lean.Json.arr.injEq, Array.mk.injEq, List.cons.injEq, and_true, and_assoc,
          exists_and_left, exists_eq_left']
        cases hh : Serialization.JsonRpc.array "hashes"
          (Execution.Rpc.versionedHash "versioned hash" · true) h <;>
          cases hb : Serialization.JsonRpc.fixedBytes "indices_bitarray"
              CELL_BITARRAY_BYTES b true <;>
          cases bits <;>
          simp [hh, hb, bind, Except.bind, pure, Except.pure]
      | _ :: _ :: _ :: _ => simp [bind, Except.bind, pure, Except.pure]
    · simp only [hv, decide_false, Nat.not_le.mp hv, false_and, or_false, true_and]
      match xs with
      | [] => simp [bind, Except.bind, pure, Except.pure]
      | [h] =>
        simp only [Lean.Json.arr.injEq, Array.mk.injEq, List.cons.injEq, and_true]
        cases hh : Serialization.JsonRpc.array "hashes"
          (Execution.Rpc.versionedHash "versioned hash" · true) h <;> cases bits <;>
          simp [hh, bind, Except.bind, pure, Except.pure]
      | _ :: _ :: _ => simp [bind, Except.bind, pure, Except.pure]
  | _ => simp [getBlobsParams, Serialization.JsonRpc.paramsArray, bind, Except.bind]

/-- The decoder of the parameters reads back the hashes and the bitarray that the writer writes.

A bitarray is given exactly from version 4. -/
theorem getBlobsParams_json {version : Nat} (hashes : List VersionedHash)
    (bits : Option CellBitarray) (four : bits.isSome ↔ 4 ≤ version) :
    getBlobsParams version (getBlobsParamsJson hashes bits) =
      .ok { versionedHashes := hashes, indicesBitarray := bits } := by
  have count : decide (getBlobsParamCount version = 2) = decide (4 ≤ version) := by
    unfold getBlobsParamCount
    by_cases hv : 4 ≤ version <;> simp [hv]
  cases bits with
  | none =>
    have hv : ¬ 4 ≤ version := by simpa using four
    simp [hv, getBlobsParams, getBlobsParamsJson, Serialization.JsonRpc.paramsArray, count,
      Execution.Rpc.array_versionedHash_listJson, bind, Except.bind, pure, Except.pure]
  | some b =>
    have hv : 4 ≤ version := by simpa using four
    simp [hv, getBlobsParams, getBlobsParamsJson, Serialization.JsonRpc.paramsArray, count,
      Execution.Rpc.array_versionedHash_listJson, Serialization.JsonRpc.fixedBytes_dataJson,
      bind, Except.bind, pure, Except.pure]

/-! ## The answer as JSON -/

/-- A proof reads back from its bytes written as data. -/
private theorem proofOfJson_dataJson (p : KZGProof) :
    proofOfJson (Serialization.JsonRpc.dataJson p.bytes.toList) = .ok p := by
  unfold proofOfJson
  rw [Serialization.JsonRpc.fixedBytes_dataJson]
  rfl

/-- A proof decodes exactly from `0x` and digits that lowercase to the hex of its bytes. -/
private theorem proofOfJson_eq_ok_iff {j : Lean.Json} {p : KZGProof} :
    proofOfJson j = .ok p ↔ CaseFoldsTo j (.str (hexString p.bytes.toList)) := by
  obtain ⟨b⟩ := p
  rw [← Serialization.JsonRpc.fixedBytes_true_eq_ok_iff (what := "proof") (n := 48)]
  unfold proofOfJson
  rcases h : Serialization.JsonRpc.fixedBytes "proof" 48 j true with e | v <;>
    simp [Functor.map, Except.map]

/-- A blob and its proof read back from their JSON. -/
theorem blobAndProofV1OfJson_json (x : BlobAndProofV1) :
    blobAndProofV1OfJson (blobAndProofV1Json x) = .ok x := by
  have hd : [("blob", Serialization.JsonRpc.dataJson x.blob.toList),
      ("proof", Serialization.JsonRpc.dataJson x.proof.bytes.toList)].Pairwise
      fun a b => a.1 ≠ b.1 := by simp
  obtain ⟨fs, hfs, hp⟩ := Serialization.JsonRpc.fields_mkObj "blobAndProof" hd
    (by simp [Serialization.JsonRpc.dataJson])
  have hex : Serialization.JsonRpc.hasExactly fs ["blob", "proof"] = true :=
    Serialization.JsonRpc.hasExactly_of_perm hp
  have r1 := Serialization.JsonRpc.field_of_perm (what := "blobAndProof") hp hd
    (List.mem_cons_self ..)
  have r2 := Serialization.JsonRpc.field_of_perm (what := "blobAndProof") hp hd
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold blobAndProofV1OfJson blobAndProofV1Json
  simp only [bind, Except.bind, hfs, hex, ite_true, r1, r2,
      Serialization.JsonRpc.fixedBytes_dataJson,
    proofOfJson_dataJson, pure, Except.pure]

/-- A blob and the proofs of its cells read back from their JSON. -/
theorem blobAndProofV2OfJson_json (x : BlobAndProofV2) :
    blobAndProofV2OfJson (blobAndProofV2Json x) = .ok x := by
  have hd : [("blob", Serialization.JsonRpc.dataJson x.blob.toList),
      ("proofs", Serialization.JsonRpc.listJson (Serialization.JsonRpc.dataJson ·.bytes.toList)
        x.proofs.toList)].Pairwise fun a b => a.1 ≠ b.1 := by simp
  obtain ⟨fs, hfs, hp⟩ := Serialization.JsonRpc.fields_mkObj "blobAndProof" hd
    (by simp [Serialization.JsonRpc.dataJson, Serialization.JsonRpc.listJson])
  have hex : Serialization.JsonRpc.hasExactly fs ["blob", "proofs"] = true :=
    Serialization.JsonRpc.hasExactly_of_perm hp
  have r1 := Serialization.JsonRpc.field_of_perm (what := "blobAndProof") hp hd
    (List.mem_cons_self ..)
  have r2 := Serialization.JsonRpc.field_of_perm (what := "blobAndProof") hp hd
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold blobAndProofV2OfJson blobAndProofV2Json
  simp only [bind, Except.bind, hfs, hex, ite_true, r1, r2,
      Serialization.JsonRpc.fixedBytes_dataJson,
    Serialization.JsonRpc.array_listJson_of _ proofOfJson_dataJson, Vector.toArray_toList,
    exactArray_toArray, pure, Except.pure]

/-- A JSON value reads as a blob and its proof exactly when it is an object of the form below.

A member whose value is `null` counts as absent. -/
theorem blobAndProofV1OfJson_eq_ok_iff {j : Lean.Json} {x : BlobAndProofV1} :
    blobAndProofV1OfJson j = .ok x ↔
      -- The value is an object with the members `fs`.
      ∃ fs, Serialization.JsonRpc.fields "blobAndProof" j = .ok fs ∧
        -- Its members are `blob` and `proof`, each once.
        Serialization.JsonRpc.hasExactly fs ["blob", "proof"] = true ∧
        -- The blob is hex in either case, which lowercases to the hex of the blob.
        (∃ blob, fs.lookup "blob" = some blob ∧
          CaseFoldsTo blob (.str (hexString x.blob.toList))) ∧
        -- The proof is hex in either case, which lowercases to the hex of the proof.
        ∃ proof, fs.lookup "proof" = some proof ∧
          CaseFoldsTo proof (.str (hexString x.proof.bytes.toList)) := by
  unfold blobAndProofV1OfJson
  simp only [bind_ok_iff]
  refine exists_congr fun fs => and_congr_right fun _ => ?_
  by_cases hex : Serialization.JsonRpc.hasExactly fs ["blob", "proof"] = true
  · rw [and_iff_right hex]
    simp only [hex, ↓reduceIte, bind_ok_iff, Serialization.JsonRpc.field_eq_ok_iff,
      Serialization.JsonRpc.fixedBytes_true_eq_ok_iff, proofOfJson_eq_ok_iff, pure, Except.pure,
      Except.ok.injEq]
    obtain ⟨blob, proof⟩ := x
    constructor
    · rintro ⟨jb, hb, blob, hcb, jp, hp, proof, hcp, he⟩
      cases he
      exact ⟨⟨jb, hb, hcb⟩, jp, hp, hcp⟩
    · rintro ⟨⟨jb, hb, hcb⟩, jp, hp, hcp⟩
      exact ⟨jb, hb, blob, hcb, jp, hp, proof, hcp, rfl⟩
  -- Any other set of members fails, never with a blob.
  · simp [hex, bind, Except.bind, Serialization.JsonRpc.reject]

/-- A JSON value reads as a blob and its cell proofs exactly when it is an object of the form below.

A member whose value is `null` counts as absent. -/
theorem blobAndProofV2OfJson_eq_ok_iff {j : Lean.Json} {x : BlobAndProofV2} :
    blobAndProofV2OfJson j = .ok x ↔
      -- The value is an object with the members `fs`.
      ∃ fs, Serialization.JsonRpc.fields "blobAndProof" j = .ok fs ∧
        -- Its members are `blob` and `proofs`, each once.
        Serialization.JsonRpc.hasExactly fs ["blob", "proofs"] = true ∧
        -- The blob is hex in either case, which lowercases to the hex of the blob.
        (∃ blob, fs.lookup "blob" = some blob ∧
          CaseFoldsTo blob (.str (hexString x.blob.toList))) ∧
        -- The proofs are an array of one item per cell proof.
        ∃ proofs, fs.lookup "proofs" = some proofs ∧
          ∃ items : List Lean.Json, proofs = .arr items.toArray ∧
            -- Each item lowercases to the hex of its proof.
            List.Forall₂ (fun i p => CaseFoldsTo i (.str (hexString p.bytes.toList))) items
              x.proofs.toList := by
  unfold blobAndProofV2OfJson
  simp only [bind_ok_iff]
  refine exists_congr fun fs => and_congr_right fun _ => ?_
  by_cases hex : Serialization.JsonRpc.hasExactly fs ["blob", "proofs"] = true
  · rw [and_iff_right hex]
    simp only [hex, ↓reduceIte, bind_ok_iff, Serialization.JsonRpc.field_eq_ok_iff,
      Serialization.JsonRpc.fixedBytes_true_eq_ok_iff,
      Serialization.JsonRpc.array_eq_ok_iff_of_rel fun _ _ => proofOfJson_eq_ok_iff]
    obtain ⟨blob, proofs⟩ := x
    constructor
    · rintro ⟨jb, hb, blob, hcb, jp, hp, l, ⟨items, rfl, hrel⟩, v, made, h⟩
      simp only [pure, Except.pure, Except.ok.injEq, BlobAndProofV2.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      -- Only a count of one proof per cell reads, and it keeps the proofs.
      have same : l = v.toArray.toList := by
        simpa using congrArg Array.toList (exactArray_eq_ok_iff.mp made).symm
      subst same
      exact ⟨⟨jb, hb, hcb⟩, _, hp, items, rfl, hrel⟩
    · rintro ⟨⟨jb, hb, hcb⟩, jp, hp, items, rfl, hrel⟩
      refine ⟨jb, hb, blob, hcb, _, hp, proofs.toList, ⟨items, rfl, hrel⟩, proofs, ?_, rfl⟩
      rw [Vector.toArray_toList]
      exact exactArray_toArray proofs _
  -- Any other set of members fails, never with a blob.
  · simp [hex, bind, Except.bind, Serialization.JsonRpc.reject]

/-- A list of optional byte strings of a size reads back from its encoding as data. -/
private theorem array_nullable_fixedBytes_listJson {n : Nat} (what w : String)
    (l : List (Option (Vector UInt8 n))) :
    Serialization.JsonRpc.array what (Serialization.JsonRpc.nullable
      (Serialization.JsonRpc.fixedBytes w n · true))
      (Serialization.JsonRpc.listJson (Serialization.JsonRpc.optionJson
        (Serialization.JsonRpc.dataJson ·.toList)) l) = .ok l :=
  Serialization.JsonRpc.array_listJson_of what (Serialization.JsonRpc.nullable_optionJson
    (fun v => Serialization.JsonRpc.fixedBytes_dataJson w v true)
    (fun _ => Base.Toolchain.Json.isNull_str _)) l

/-- A list of optional proofs reads back from its encoding as data. -/
private theorem array_nullable_proofOfJson_listJson (l : List (Option KZGProof)) :
    Serialization.JsonRpc.array "proofs" (Serialization.JsonRpc.nullable proofOfJson)
      (Serialization.JsonRpc.listJson (Serialization.JsonRpc.optionJson
        (Serialization.JsonRpc.dataJson ·.bytes.toList)) l) = .ok l :=
  Serialization.JsonRpc.array_listJson_of _ (Serialization.JsonRpc.nullable_optionJson
    proofOfJson_dataJson (fun _ => Base.Toolchain.Json.isNull_str _)) l

/-- Encoding the images of a list encodes each item through the composite encoder. -/
private theorem listJson_map_option {α β : Type} (g : α → Lean.Json) (h : β → α)
    (l : List β) {g' : β → Lean.Json} (hg : ∀ x, g' x = g (h x)) :
    Serialization.JsonRpc.listJson g' l = Serialization.JsonRpc.listJson g (l.map h) := by
  unfold Serialization.JsonRpc.listJson
  congr 1
  apply Array.toList_inj.mp
  simp only [Array.toList_map, List.map_map]
  exact List.map_congr_left fun x _ => by simp [hg]

/-- Reading the cells and the proofs that a list of entries splits into gives back the entries. -/
private theorem mapM_cellAndProof (l : List (Option (Cell × KZGProof))) :
    ((l.map (·.map Prod.fst)).zip (l.map (·.map Prod.snd))).mapM cellAndProof = .ok l := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o <;> simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, Option.map_none,
      Option.map_some, cellAndProof, ih, bind, Except.bind, pure, Except.pure]

/-- The selected cells of a blob read back from their JSON, with `null` at the same positions. -/
theorem blobCellsOfJson_json (x : BlobCellsAndProofsV1) :
    blobCellsOfJson (blobCellsJson x) = .ok x := by
  have c1 : Serialization.JsonRpc.listJson
      (Serialization.JsonRpc.optionJson (Serialization.JsonRpc.dataJson ·.1.toList)) x.cells =
      Serialization.JsonRpc.listJson (Serialization.JsonRpc.optionJson
        (Serialization.JsonRpc.dataJson ·.toList)) (x.cells.map (·.map Prod.fst)) :=
    listJson_map_option _ _ _ (fun o => by cases o <;> rfl)
  have c2 : Serialization.JsonRpc.listJson
      (Serialization.JsonRpc.optionJson (Serialization.JsonRpc.dataJson ·.2.bytes.toList)) x.cells =
      Serialization.JsonRpc.listJson (Serialization.JsonRpc.optionJson
        (Serialization.JsonRpc.dataJson ·.bytes.toList)) (x.cells.map (·.map Prod.snd)) :=
    listJson_map_option _ _ _ (fun o => by cases o <;> rfl)
  have hd : [("blob_cells", Serialization.JsonRpc.listJson (Serialization.JsonRpc.optionJson
      (Serialization.JsonRpc.dataJson ·.toList)) (x.cells.map (·.map Prod.fst))),
      ("proofs", Serialization.JsonRpc.listJson (Serialization.JsonRpc.optionJson
      (Serialization.JsonRpc.dataJson ·.bytes.toList)) (x.cells.map (·.map Prod.snd)))
      ].Pairwise fun a b => a.1 ≠ b.1 := by simp
  obtain ⟨fs, hfs, hp⟩ := Serialization.JsonRpc.fields_mkObj "blobCells" hd
    (by simp [Serialization.JsonRpc.listJson])
  have hex : Serialization.JsonRpc.hasExactly fs ["blob_cells", "proofs"] = true :=
    Serialization.JsonRpc.hasExactly_of_perm hp
  have r1 := Serialization.JsonRpc.field_of_perm (what := "blobCells") hp hd
    (List.mem_cons_self ..)
  have r2 := Serialization.JsonRpc.field_of_perm (what := "blobCells") hp hd
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold blobCellsOfJson blobCellsJson
  rw [c1, c2]
  simp only [bind, Except.bind, hfs, hex, ite_true, r1, r2,
    array_nullable_fixedBytes_listJson, array_nullable_proofOfJson_listJson,
    List.length_map, pure, Except.pure, mapM_cellAndProof]

/-- A value that reads as optional is `null` exactly when it reads as absent. -/
private theorem isNull_of_nullable {α : Type} {f : Lean.Json → Serialization.JsonRpc.Read α}
    {j : Lean.Json} {o : Option α} (h : Serialization.JsonRpc.nullable f j = .ok o) :
    j.isNull = o.isNone := by
  cases j with
  | null => simp only [Serialization.JsonRpc.nullable, pure, Except.pure, Except.ok.injEq] at h
            subst h; exact Base.Toolchain.Json.isNull_null
  | _ =>
    revert h
    simp only [Serialization.JsonRpc.nullable]
    cases f _ <;> simp [Functor.map, Except.map]
    rintro rfl
    simp [Base.Toolchain.Json.isNull_eq]

/-- A cell and its proof that read as one entry are both absent or both present, as the entry is.
-/
private theorem isNone_of_cellAndProof {c : Option Cell} {p : Option KZGProof}
    {r : Option (Cell × KZGProof)} (h : cellAndProof (c, p) = .ok r) :
    c.isNone = p.isNone ∧ r.isNone = c.isNone := by
  cases c <;> cases p <;> simp_all [cellAndProof, pure, Except.pure]
  subst h
  rfl

/-- Cells decode only from two arrays of one length, with `null` at the same positions.

Their number is the length of the arrays, and a decoded entry is absent exactly at a `null` cell.

Step 4 of `engine_getBlobsV4` asks for one direction of this rule, and EthLib requires both. -/
theorem blobCellsOfJson_nulls {j : Lean.Json} {x : BlobCellsAndProofsV1}
    (h : blobCellsOfJson j = .ok x) :
    ∃ fs cells proofs, Serialization.JsonRpc.fields "blobCells" j = .ok fs ∧
      fs.lookup "blob_cells" = some (.arr cells) ∧ fs.lookup "proofs" = some (.arr proofs) ∧
      cells.size = proofs.size ∧ x.cells.length = cells.size ∧
      (∀ i (hc : i < cells.size) (hp : i < proofs.size), cells[i].isNull = proofs[i].isNull) ∧
      ∀ i (hx : i < x.cells.length) (hc : i < cells.size), x.cells[i].isNone = cells[i].isNull := by
  unfold blobCellsOfJson at h
  rcases hf : Serialization.JsonRpc.fields "blobCells" j with e | fs
  · simp [hf, bind, Except.bind] at h
  by_cases hex : Serialization.JsonRpc.hasExactly fs ["blob_cells", "proofs"] = true
  case neg => simp [hf, hex, bind, Except.bind] at h
  rcases hc : Serialization.JsonRpc.field "blobCells" fs "blob_cells" with e | cj
  · simp [hf, hex, hc, bind, Except.bind] at h
  rcases hc2 : Serialization.JsonRpc.array "blob_cells"
    (Serialization.JsonRpc.nullable
        (Serialization.JsonRpc.fixedBytes "cell" BYTES_PER_CELL · true)) cj with
    e | cl
  · simp [hf, hex, hc, hc2, bind, Except.bind] at h
  rcases hp : Serialization.JsonRpc.field "blobCells" fs "proofs" with e | pj
  · simp [hf, hex, hc, hc2, hp, bind, Except.bind] at h
  rcases hp2 : Serialization.JsonRpc.array "proofs"
    (Serialization.JsonRpc.nullable proofOfJson) pj with e | pl
  · simp [hf, hex, hc, hc2, hp, hp2, bind, Except.bind] at h
  by_cases hlen : cl.length = pl.length
  case neg => simp [hf, hex, hc, hc2, hp, hp2, hlen, bind, Except.bind] at h
  rcases hm : (cl.zip pl).mapM cellAndProof with e | ys
  · simp [hf, hex, hc, hc2, hp, hp2, hlen, hm, bind, Except.bind] at h
  simp only [hf, hex, hc, hc2, hp, hp2, hlen, hm, bind, Except.bind, pure, Except.pure,
    ↓reduceIte, Except.ok.injEq] at h
  subst h
  obtain ⟨cs, rfl, hcl, hcg⟩ := Serialization.JsonRpc.array_eq_ok_iff.mp hc2
  obtain ⟨ps, rfl, hpl, hpg⟩ := Serialization.JsonRpc.array_eq_ok_iff.mp hp2
  have hsz : cs.size = ps.size := by omega
  refine ⟨fs, cs, ps, rfl, Serialization.JsonRpc.field_eq_ok_iff.mp hc,
    Serialization.JsonRpc.field_eq_ok_iff.mp hp, hsz, ?_, ?_, ?_⟩
  · rw [mapM_ok_length hm, List.length_zip]
    omega
  · intro i hi hi'
    have hz : i < (cl.zip pl).length := by rw [List.length_zip]; omega
    have h1 := mapM_ok_getElem hm i hz
    simp only [List.getElem_zip] at h1
    rw [isNull_of_nullable (hcg i hi), isNull_of_nullable (hpg i hi')]
    exact (isNone_of_cellAndProof h1).1
  · intro i hx hi
    have hz : i < (cl.zip pl).length := by rw [List.length_zip]; omega
    have h1 := mapM_ok_getElem hm i hz
    simp only [List.getElem_zip] at h1
    rw [isNull_of_nullable (hcg i hi)]
    exact (isNone_of_cellAndProof h1).2

/-- An answer of version 1 reads back from its JSON, with `null` at the same entries. -/
theorem getBlobsV1OfJson_json (blobs : List (Option BlobAndProofV1)) :
    getBlobsV1OfJson (getBlobsV1Json blobs) = .ok blobs := by
  unfold getBlobsV1OfJson getBlobsV1Json
  rw [Serialization.JsonRpc.array_listJson_of _
    (Serialization.JsonRpc.nullable_optionJson blobAndProofV1OfJson_json fun _ =>
      Base.Toolchain.Json.isNull_mkObj _)]
  rfl

/-- An answer of version 2 reads back from its JSON, a list or `null` alone. -/
theorem getBlobsV2OfJson_json (blobs : Option (List BlobAndProofV2)) :
    getBlobsV2OfJson (getBlobsV2Json blobs) = .ok blobs := by
  unfold getBlobsV2OfJson getBlobsV2Json
  rw [Serialization.JsonRpc.nullable_optionJson
    (Serialization.JsonRpc.array_listJson_of _ blobAndProofV2OfJson_json)
    (fun _ => Base.Toolchain.Json.isNull_arr _)]
  rfl

/-- An answer of version 3 reads back from its JSON, a list or `null` alone. -/
theorem getBlobsV3OfJson_json (blobs : Option (List (Option BlobAndProofV2))) :
    getBlobsV3OfJson (getBlobsV3Json blobs) = .ok blobs := by
  unfold getBlobsV3OfJson getBlobsV3Json
  rw [Serialization.JsonRpc.nullable_optionJson (Serialization.JsonRpc.array_listJson_of _
    (Serialization.JsonRpc.nullable_optionJson
    blobAndProofV2OfJson_json fun _ => Base.Toolchain.Json.isNull_mkObj _))
    (fun _ => Base.Toolchain.Json.isNull_arr _)]
  rfl

/-- An answer of version 4 reads back from its JSON, a list or `null` alone. -/
theorem getBlobsV4OfJson_json (blobs : Option (List (Option BlobCellsAndProofsV1))) :
    getBlobsV4OfJson (getBlobsV4Json blobs) = .ok blobs := by
  unfold getBlobsV4OfJson getBlobsV4Json
  rw [Serialization.JsonRpc.nullable_optionJson (Serialization.JsonRpc.array_listJson_of _
    (Serialization.JsonRpc.nullable_optionJson
    blobCellsOfJson_json fun _ => Base.Toolchain.Json.isNull_mkObj _))
    (fun _ => Base.Toolchain.Json.isNull_arr _)]
  rfl

end EthLib.Engine
