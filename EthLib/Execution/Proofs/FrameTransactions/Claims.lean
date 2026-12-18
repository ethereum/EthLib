module

public import EthLib.Execution.FrameTransactions.Types
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.U256

/-!
# Proofs: the claim of a proof frame

The claim and the proof of a proof frame split its data.

A claim that the static rules accept has 66 to 130 bytes.

Resolution keeps the two length bytes and the key.

With the 40-byte signature hash, it also keeps the length of the claim.

Data that starts with the claim of other data reads the same claim from it.

The claim of a 32-byte key on a 32-byte message is valid when its key is not zero.

A zero message resolves to the 32-byte signature hash, and any other message stays.
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

open EthLib.Base (U256 bytesOfVector)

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

/-! ## The claim of a 32-byte key on a 32-byte message -/

private theorem toList_wordClaim (key msg : U256) : (wordClaim key msg).data.toList =
    [32, 32] ++ ((U256.toBeBytes key).toList ++ (U256.toBeBytes msg).toList) := by
  simp [wordClaim]
  rfl

private theorem eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a
  cases b
  simp_all

private theorem claimKeyLength_wordClaim (key msg : U256) :
    claimKeyLength (wordClaim key msg) = 32 := by
  simp [claimKeyLength, wordClaim]

private theorem claimMessageLength_wordClaim (key msg : U256) :
    claimMessageLength (wordClaim key msg) = 32 := by
  simp [claimMessageLength, wordClaim]

/-- The claim of a 32-byte key on a 32-byte message has 66 bytes. -/
theorem claimLength_wordClaim (key msg : U256) : claimLength (wordClaim key msg) = 66 := by
  simp [claimLength, claimKeyLength_wordClaim, claimMessageLength_wordClaim]

private theorem toList_key_wordClaim (key msg : U256) :
    ((wordClaim key msg).extract 2 34).data.toList = (U256.toBeBytes key).toList := by
  simp only [ByteArray.data_extract, Array.toList_extract, toList_wordClaim,
    List.extract_eq_take_drop]
  simp

private theorem toList_msg_wordClaim (key msg : U256) :
    ((wordClaim key msg).extract 34 66).data.toList = (U256.toBeBytes msg).toList := by
  simp only [ByteArray.data_extract, Array.toList_extract, toList_wordClaim,
    List.extract_eq_take_drop]
  simp [List.take_of_length_le]

private theorem toList_toBeBytes_zero : (U256.toBeBytes 0).toList = List.replicate 32 0 := by
  decide

private theorem any_toBeBytes {w : U256} (hw : w ≠ 0) :
    (U256.toBeBytes w).toList.any (· != 0) := by
  cases h : (U256.toBeBytes w).toList.any (· != 0)
  · exfalso
    apply hw
    apply U256.toBeBytes_inj
    apply Vector.toList_inj.mp
    rw [toList_toBeBytes_zero, List.eq_replicate_iff]
    simp only [List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not] at h
    exact ⟨by simp, h⟩
  · rfl

/-- The claim of a nonzero 32-byte key on a 32-byte message is valid. -/
theorem validClaim_wordClaim {key : U256} (msg : U256) (hkey : key ≠ 0) :
    validClaim (wordClaim key msg) = true := by
  have nonzero : claimKeyNonzero (wordClaim key msg) = true := by
    unfold claimKeyNonzero
    rw [claimKeyLength_wordClaim, ← Array.any_toList]
    exact toList_key_wordClaim key msg ▸ any_toBeBytes hkey
  have size : (wordClaim key msg).size = 66 := by simp [wordClaim]
  simp [validClaim, claimKeyLength_wordClaim, claimMessageLength_wordClaim, claimLength_wordClaim,
    size, nonzero]

/-- A zero 32-byte message resolves to the first 32 bytes of the 40-byte signature hash. -/
theorem resolveClaim_wordClaim_zero (key : U256) (hash40 : Vector UInt8 40) :
    resolveClaim (wordClaim key 0) (bytesOfVector hash40) =
      wordClaim key (U256.fromBeBytes (signatureHashPrefix hash40)) := by
  unfold resolveClaim
  simp only [claimKeyLength_wordClaim, claimMessageLength_wordClaim, claimLength_wordClaim]
  have zero : ((wordClaim key 0).extract (2 + 32) 66).data.all (· == 0) = true := by
    rw [← Array.all_toList, toList_msg_wordClaim, toList_toBeBytes_zero]
    decide
  split
  rotate_left
  · rename_i h
    exact absurd ⟨by simp, zero⟩ h
  apply eq_of_toList
  rw [toList_wordClaim, U256.toBeBytes_fromBeBytes, ByteArray.data_append, Array.toList_append,
    ByteArray.data_extract, ByteArray.data_extract, Array.toList_extract, Array.toList_extract,
    toList_wordClaim]
  simp only [List.extract_eq_take_drop, List.drop_zero]
  have hprefix : List.take 32 hash40.toArray.toList =
      (Vector.ofFn fun i : Fin 32 => hash40[i.val]).toList := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  simp [signatureHashPrefix, bytesOfVector, hprefix]

/-- A nonzero 32-byte message stays as it is when the claim is resolved. -/
theorem resolveClaim_wordClaim_of_ne (key : U256) {msg : U256} (hmsg : msg ≠ 0)
    (sigHash40 : ByteArray) :
    resolveClaim (wordClaim key msg) sigHash40 = wordClaim key msg := by
  unfold resolveClaim
  simp only [claimKeyLength_wordClaim, claimMessageLength_wordClaim, claimLength_wordClaim]
  have nonzero : ((wordClaim key msg).extract (2 + 32) 66).data.all (· == 0) = false := by
    rw [← Array.all_toList, toList_msg_wordClaim]
    have := any_toBeBytes hmsg
    simp only [List.any_eq_true, bne_iff_ne, ne_eq] at this
    obtain ⟨x, hx, hne⟩ := this
    simp only [List.all_eq_false, beq_iff_eq]
    exact ⟨x, hx, hne⟩
  split
  · rename_i h
    rw [nonzero] at h
    exact absurd h.2 Bool.false_ne_true
  apply eq_of_toList
  rw [ByteArray.data_extract, Array.toList_extract, toList_wordClaim]
  simp [List.take_of_length_le]

end EthLib.Execution.FrameTransactions
