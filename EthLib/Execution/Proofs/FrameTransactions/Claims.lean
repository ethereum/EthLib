module

public import EthLib.Execution.FrameTransactions.Types
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: the claim of a proof frame

The claim and the proof of a proof frame split its data.

A claim that the static rules accept has 66 to 130 bytes.

Resolution keeps the two length bytes and the key.

With the 40-byte signature hash, it also keeps the length of the claim.

Data that starts with the claim of other data reads the same claim from it.
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

/-- The claim of a frame, then its proof, is its data. -/
theorem Frame.claim_append_proof (frame : Frame) : frame.claim ++ frame.proof = frame.data := by
  unfold Frame.claim Frame.proof
  rw [ByteArray.extract_append_extract]
  ext1
  simp

/-- The claim of a frame and its proof have as many bytes as its data. -/
theorem Frame.claim_size_add_proof_size (frame : Frame) :
    frame.claim.size + frame.proof.size = frame.data.size := by
  rw [← ByteArray.size_append, frame.claim_append_proof]

/-- A claim that the static rules accept has 66 to 130 bytes, and the data holds all of them. -/
theorem claimLength_bounds_of_validClaim {data : ByteArray} (valid : validClaim data = true) :
    66 ≤ claimLength data ∧ claimLength data ≤ 130 ∧ claimLength data ≤ data.size := by
  simp only [validClaim, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨keyLength, messageLength⟩, fits⟩, -⟩ := valid
  unfold claimLength at fits ⊢
  omega

/-- Resolution of a claim that the data holds keeps its two length bytes and its key. -/
theorem extract_resolveClaim {data : ByteArray} (sigHash40 : ByteArray)
    (fits : claimLength data ≤ data.size) :
    (resolveClaim data sigHash40).extract 0 (2 + claimKeyLength data) =
      data.extract 0 (2 + claimKeyLength data) := by
  unfold claimLength at fits
  unfold resolveClaim claimLength
  dsimp only
  split
  · rw [ByteArray.extract_append, ByteArray.extract_extract]
    have prefixSize :
        (data.extract 0 (2 + claimKeyLength data)).size = 2 + claimKeyLength data := by
      simp only [ByteArray.size_extract]
      omega
    simp only [Nat.zero_add, Nat.le_refl, Nat.min_eq_left, prefixSize, Nat.sub_self]
    simp
  · rw [ByteArray.extract_extract]
    simp

/-- Resolution of a claim that the data holds keeps its length, for a 40-byte signature hash. -/
theorem size_resolveClaim {data sigHash40 : ByteArray}
    (fits : claimLength data ≤ data.size) (hash : sigHash40.size = 40) :
    (resolveClaim data sigHash40).size = claimLength data := by
  unfold claimLength at fits
  unfold resolveClaim claimLength
  dsimp only
  split
  · simp only [ByteArray.size_append, ByteArray.size_extract, hash]
    omega
  · simp only [ByteArray.size_extract]
    omega

/-! ## Data with the same claim -/

/-- A read below `n` of the first `n` bytes is the read of the bytes. -/
private theorem getElem?_extract_zero {a : ByteArray} {n i : Nat} (h : i < n) :
    (a.extract 0 n)[i]? = a[i]? := by
  simp only [EthLib.Base.byteArray_getElem?_eq_data, ByteArray.data_extract,
    Array.getElem?_extract]
  simp
  omega

/-- The first `j` bytes of the first `n` bytes, for `j` at most `n`. -/
private theorem extract_of_extract_zero {a : ByteArray} {n i j : Nat} (h : j ≤ n) :
    (a.extract 0 n).extract i j = a.extract i j := by
  rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left h]

/-- The claim of `b` is at least its two length bytes. -/
private theorem two_le_claimLength (b : ByteArray) : 2 ≤ claimLength b := by
  unfold claimLength
  omega

/-- Data that starts with the claim of `b` has the lengths of that claim. -/
theorem claimLengths_eq_of_extract {a b : ByteArray}
    (h : a.extract 0 (claimLength b) = b.extract 0 (claimLength b)) :
    claimKeyLength a = claimKeyLength b ∧ claimMessageLength a = claimMessageLength b := by
  have hn := two_le_claimLength b
  have h0 := congrArg (·[0]?) h
  have h1 := congrArg (·[1]?) h
  simp only [getElem?_extract_zero (show 0 < claimLength b by omega),
    getElem?_extract_zero (show 1 < claimLength b by omega)] at h0 h1
  exact ⟨by simp only [claimKeyLength, h0], by simp only [claimMessageLength, h1]⟩

/-- Data that starts with the claim of `b` has a claim of the same length. -/
theorem claimLength_eq_of_extract {a b : ByteArray}
    (h : a.extract 0 (claimLength b) = b.extract 0 (claimLength b)) :
    claimLength a = claimLength b := by
  obtain ⟨hk, hm⟩ := claimLengths_eq_of_extract h
  simp only [claimLength, hk, hm]

/-- Data that starts with the claim of `b` resolves to the claim that `b` resolves to. -/
theorem resolveClaim_eq_of_extract {a b : ByteArray}
    (h : a.extract 0 (claimLength b) = b.extract 0 (claimLength b)) (sigHash40 : ByteArray) :
    resolveClaim a sigHash40 = resolveClaim b sigHash40 := by
  obtain ⟨hk, hm⟩ := claimLengths_eq_of_extract h
  have hl := claimLength_eq_of_extract h
  -- Every read of the resolution lies within the claim.
  have hread : ∀ i j, j ≤ claimLength b → a.extract i j = b.extract i j := fun i j hj => by
    rw [← extract_of_extract_zero hj, h, extract_of_extract_zero hj]
  have hstart : 2 + claimKeyLength b ≤ claimLength b := by
    unfold claimLength
    omega
  unfold resolveClaim
  simp only [hk, hm, hl, hread _ _ hstart, hread _ _ (Nat.le_refl _)]

/-- Data that starts with the claim of `b` has a nonzero key exactly when `b` does. -/
theorem claimKeyNonzero_eq_of_extract {a b : ByteArray}
    (h : a.extract 0 (claimLength b) = b.extract 0 (claimLength b)) :
    claimKeyNonzero a = claimKeyNonzero b := by
  have hk := (claimLengths_eq_of_extract h).1
  have hj : 2 + claimKeyLength b ≤ claimLength b := by
    unfold claimLength
    omega
  have hkey : a.extract 2 (2 + claimKeyLength b) = b.extract 2 (2 + claimKeyLength b) := by
    rw [← extract_of_extract_zero hj, h, extract_of_extract_zero hj]
  unfold claimKeyNonzero
  rw [hk, hkey]

/-- Data of one size that starts with the claim of `b` has a valid claim exactly when `b` does. -/
theorem validClaim_eq_of_extract {a b : ByteArray} (hsize : a.size = b.size)
    (h : a.extract 0 (claimLength b) = b.extract 0 (claimLength b)) :
    validClaim a = validClaim b := by
  obtain ⟨hk, hm⟩ := claimLengths_eq_of_extract h
  unfold validClaim
  rw [hk, hm, claimLength_eq_of_extract h, hsize, claimKeyNonzero_eq_of_extract h]

/-- A frame with new data that starts with its claim has its claim. -/
theorem Frame.claim_withData {f : Frame} {data : ByteArray}
    (h : data.extract 0 (claimLength f.data) = f.claim) : { f with data }.claim = f.claim := by
  unfold Frame.claim at h ⊢
  rw [claimLength_eq_of_extract h, h]

/-- A frame with new data of its size that starts with its claim has a proof of the same size. -/
theorem Frame.proof_size_withData {f : Frame} {data : ByteArray} (hsize : data.size = f.data.size)
    (h : data.extract 0 (claimLength f.data) = f.claim) :
    ({ f with data }).proof.size = f.proof.size := by
  unfold Frame.claim at h
  simp only [Frame.proof, ByteArray.size_extract, Nat.min_self, hsize,
    claimLength_eq_of_extract h]

end EthLib.Execution.FrameTransactions
