module

public import EthLib.Execution.Transactions.FrameGas
import EthLib.Base.Proofs.List
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.FrameTransactions.Claims
import EthLib.Execution.Proofs.Transactions.Validity
import EthLib.Serialization.Proofs.Rlp.Bound

/-!
# Proofs: the intrinsic gas and call data floor of a frame transaction

Each priced byte counts for one to four standard tokens.

A proof byte after the claim counts four tokens, whatever its value.

The base gas covers the base price, the frames and at most one transfer per frame.

Each frame adds to the floor more encoded bytes than it has data bytes.

The execution gas does not depend on the fork.

From Hegotá, only the proofs of the two protocol verifiers pay the lower floor price.

Source: [EIP-8141][eip-8141] and [EIP-7976][eip-7976].

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#gas-accounting
[eip-7976]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-7976.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Serialization.Rlp

/-! ## Call data tokens -/

/-- Each frame's data token count lies between one and four tokens per byte of frame data. -/
theorem frameDataTokens_bounds (frame : Frame) :
    frame.data.size ≤ frameDataTokens frame ∧
      frameDataTokens frame ≤ TX_DATA_TOKEN_STANDARD * frame.data.size := by
  dsimp only [frameDataTokens]
  by_cases isProof : frame.mode = .proof
  · simp only [isProof, ↓reduceIte]
    have claimBounds : _ ∧ _ :=
      ⟨size_le_calldataTokens frame.claim, calldataTokens_le_four_mul_size frame.claim⟩
    have sizes := frame.claim_size_add_proof_size
    dsimp only [TX_DATA_TOKEN_STANDARD] at claimBounds ⊢
    omega
  · simp only [isProof, ↓reduceIte]
    exact ⟨size_le_calldataTokens frame.data, calldataTokens_le_four_mul_size frame.data⟩

/-- Two proof frames of equal length and equal claim pay the same data tokens.

The proof bytes after the claim are priced by length alone, independent of their values. -/
theorem frameDataTokens_eq_of_proof {f1 f2 : Frame}
    (hp1 : f1.mode = .proof) (hp2 : f2.mode = .proof) (hsize : f1.data.size = f2.data.size)
    (hclaim : f1.claim = f2.claim) :
    frameDataTokens f1 = frameDataTokens f2 := by
  have sizes1 := f1.claim_size_add_proof_size
  have sizes2 := f2.claim_size_add_proof_size
  have proofSize : f1.proof.size = f2.proof.size := by
    rw [hclaim] at sizes1
    omega
  simp only [frameDataTokens, hp1, hp2, ↓reduceIte, hclaim, proofSize]

/-- Sum the per-frame token bounds across a list of frames. -/
private theorem sum_frameDataTokens_bounds (frames : List Frame) :
    (frames.map fun f => f.data.size).sum ≤ (frames.map frameDataTokens).sum ∧
      (frames.map frameDataTokens).sum ≤
        TX_DATA_TOKEN_STANDARD * (frames.map fun f => f.data.size).sum := by
  induction frames with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hf := frameDataTokens_bounds f
    rw [Nat.mul_add]
    omega

/-! ## Base gas and intrinsic gas -/

/-- A frame pays the transfer surcharge exactly when it sends nonzero value.

The value must go to an explicit target other than the sender. -/
theorem paysTransfer_eq_true_iff (tx : FrameTransaction) (frame : Frame) :
    paysTransfer tx frame = true ↔
      frame.value ≠ 0 ∧ ∃ target, frame.target = some target ∧ target ≠ tx.sender := by
  dsimp only [paysTransfer]
  cases ht : frame.target with
  | none =>
    simp only [Bool.and_false, Bool.false_eq_true, false_iff, not_and]
    intro _ ⟨_, hsome, _⟩
    cases hsome
  | some target =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hv, hne⟩ => ⟨hv, target, rfl, hne⟩,
      fun ⟨hv, _, hsome, hne⟩ => ⟨hv, Option.some.inj hsome ▸ hne⟩⟩

/-- The base gas lies between its value with no transfer and with a transfer in each frame. -/
theorem frameBaseGas_bounds (tx : FrameTransaction) :
    FRAME_TX_INTRINSIC_COST + FRAME_TX_PER_FRAME_COST * tx.frames.length ≤ frameBaseGas tx ∧
      frameBaseGas tx ≤
        FRAME_TX_INTRINSIC_COST +
          (FRAME_TX_PER_FRAME_COST + TX_VALUE_COST) * tx.frames.length := by
  dsimp only [frameBaseGas]
  have hfilt : (tx.frames.filter (paysTransfer tx)).length ≤ tx.frames.length :=
    List.length_filter_le (paysTransfer tx) tx.frames
  have hmul : TX_VALUE_COST * (tx.frames.filter (paysTransfer tx)).length ≤
      TX_VALUE_COST * tx.frames.length :=
    Nat.mul_le_mul_left TX_VALUE_COST hfilt
  have hdist : (FRAME_TX_PER_FRAME_COST + TX_VALUE_COST) * tx.frames.length =
      FRAME_TX_PER_FRAME_COST * tx.frames.length + TX_VALUE_COST * tx.frames.length :=
    Nat.add_mul FRAME_TX_PER_FRAME_COST TX_VALUE_COST tx.frames.length
  omega

/-- At every fork, the floor token price is at least the standard token price. -/
theorem TX_DATA_TOKEN_STANDARD_le_floor (fork : Fork) :
    TX_DATA_TOKEN_STANDARD ≤ txDataTokenFloor fork := by
  simp only [txDataTokenFloor, TX_DATA_TOKEN_STANDARD]
  split <;> omega

/-! ## The encoded frames -/

/-- The encoded bytes of frames, appended, are those of each part. -/
theorem frameContentBytes_append (frames more : List Frame) :
    frameContentBytes (frames ++ more) = do
      let c ← frameContentBytes frames
      let d ← frameContentBytes more
      return c + d := by
  induction frames with
  | nil =>
    simp only [List.nil_append, frameContentBytes]
    cases frameContentBytes more <;> simp [bind, Except.bind, pure, Except.pure]
  | cons f rest ih =>
    simp only [List.cons_append, frameContentBytes, ih]
    cases encode f.toItem <;> cases frameContentBytes rest <;> cases frameContentBytes more <;>
      simp [bind, Except.bind, pure, Except.pure, Nat.add_assoc]

/-- Each frame encodes to more bytes than its data. -/
theorem frameContentBytes_ge {frames : List Frame} {c : Nat}
    (h : frameContentBytes frames = .ok c) :
    (frames.map fun f => f.data.size + 1).sum ≤ c := by
  induction frames generalizing c with
  | nil => simp
  | cons f rest ih =>
    simp only [frameContentBytes] at h
    cases he : encode f.toItem with
    | error e => simp [he, bind, Except.bind] at h
    | ok bytes =>
      cases hr : frameContentBytes rest with
      | error e => simp [he, hr, bind, Except.bind] at h
      | ok r =>
        simp only [he, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hrest := ih hr
        -- The data item sits in the list of the frame, which encodes to more bytes than it.
        obtain ⟨-, hmem⟩ := encode_list_size_gt _ bytes he
        obtain ⟨ed, hed, hlt⟩ := hmem (Codec.toItem f.data) (by simp)
        have hle := size_le_encode_bytes_size f.data ed hed
        simp only [List.map_cons, List.sum_cons]
        omega

/-- Frames whose encodings have the same lengths, in order, have the same encoded bytes. -/
theorem frameContentBytes_congr : (fs gs : List Frame) →
    fs.map (fun f => (encode f.toItem).map ByteArray.size) =
      gs.map (fun g => (encode g.toItem).map ByteArray.size) →
    frameContentBytes fs = frameContentBytes gs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | f :: fs, g :: gs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hfg, hrest⟩ := h
    simp only [frameContentBytes, frameContentBytes_congr fs gs hrest]
    cases hf : encode f.toItem <;> cases hg : encode g.toItem <;> rw [hf, hg] at hfg <;>
      simp only [Except.map, Except.error.injEq, Except.ok.injEq, reduceCtorEq] at hfg <;>
      simp [hfg, bind, Except.bind]

/-- New data of the same length, as a single low byte exactly when the old, keeps the frame length.
-/
theorem encode_frame_size_withData {f : Frame} {data : ByteArray} (hsize : data.size = f.data.size)
    (hsingle : isSingleLowByte data = isSingleLowByte f.data) :
    (encode ({ f with data } : Frame).toItem).map ByteArray.size =
      (encode f.toItem).map ByteArray.size := by
  apply encode_list_size_congr
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, true_and]
  exact encode_bytes_size_congr hsize hsingle

/-! ## The call data floor -/

/-- Only a proof frame that names one of the two verifiers pays the lower rate from Hegotá. -/
theorem proofFloorBytes_eq (fork : Fork) (frame : Frame) :
    proofFloorBytes fork frame =
      if frame.mode = .proof ∧ .hegota ≤ fork ∧
          (frame.target = some SECP256K1_VERIFIER ∨ frame.target = some LEANSPHINCS_VERIFIER)
      then frame.proof.size else 0 := by
  cases ht : frame.target <;>
    simp [proofFloorBytes, ht, isProtocolVerifier, protocolVerifierAddresses, Frame.proof]

/-- The proof bytes at the lower rate all lie in the frame data. -/
theorem proofFloorBytes_le_data_size (fork : Fork) (frame : Frame) :
    proofFloorBytes fork frame ≤ frame.data.size := by
  unfold proofFloorBytes
  split <;> omega

private theorem sum_proofFloorBytes_le (fork : Fork) (frames : List Frame) :
    (frames.map (proofFloorBytes fork)).sum ≤ (frames.map fun f => f.data.size + 1).sum :=
  sum_map_le_sum_map fun f _ => Nat.le_succ_of_le (proofFloorBytes_le_data_size fork f)

/-- The proof bytes that pay the lower price never exceed the number of encoded bytes. -/
theorem sum_proofFloorBytes_le_frameContentBytes (fork : Fork) {frames : List Frame} {c : Nat}
    (h : frameContentBytes frames = .ok c) :
    (frames.map (proofFloorBytes fork)).sum ≤ c :=
  Nat.le_trans (sum_proofFloorBytes_le fork frames) (frameContentBytes_ge h)

/-- The intrinsic gas of a frame transaction, from the encoded frames. -/
theorem frameIntrinsicGas_ok {fork : Fork} {tx : FrameTransaction} {g : FrameIntrinsicGas}
    -- The computation succeeds.
    (h : frameIntrinsicGas fork tx = .ok g) :
    -- The frames encode to this many bytes.
    ∃ contentBytes, frameContentBytes tx.frames = .ok contentBytes ∧
      -- The standard charge includes every token of the frame data.
      g.execution =
        frameBaseGas tx + TX_DATA_TOKEN_STANDARD * (tx.frames.map frameDataTokens).sum ∧
      -- The floor prices the encoded bytes, with one rate for selected proofs.
      g.calldataFloor = FRAME_TX_INTRINSIC_COST +
        frameFloorGas fork contentBytes (tx.frames.map (proofFloorBytes fork)).sum := by
  unfold frameIntrinsicGas at h
  cases hc : frameContentBytes tx.frames with
  | error e => simp [hc, bind, Except.bind] at h
  | ok contentBytes =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨contentBytes, rfl, rfl, rfl⟩

/-- From Glamsterdam the floor is 9000 gas plus 64 per encoded byte, less 16 per proof byte.

Only the proofs of the two protocol verifiers count, from Hegotá. -/
theorem frameIntrinsicGas_calldataFloor_add {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} {c : Nat} (glamsterdam : .glamsterdam ≤ fork)
    (h : frameIntrinsicGas fork tx = .ok g) (hc : frameContentBytes tx.frames = .ok c) :
    g.calldataFloor + 16 * (tx.frames.map (proofFloorBytes fork)).sum =
      FRAME_TX_INTRINSIC_COST + 64 * c := by
  obtain ⟨d, hd, -, hfloor⟩ := frameIntrinsicGas_ok h
  rw [hc, Except.ok.injEq] at hd
  rw [hfloor, ← hd, frameFloorGas, txDataTokenFloor_of_glamsterdam_le glamsterdam,
    TX_DATA_TOKEN_STANDARD, PROOF_FLOOR_GAS_PER_BYTE]
  -- The subtraction of the proof bytes from the encoded length is exact.
  have := sum_proofFloorBytes_le_frameContentBytes fork hc
  omega

/-- The floor covers the data and at least one extra byte per frame, at their respective rates. -/
theorem frameIntrinsicGas_calldataFloor_ge {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} (h : frameIntrinsicGas fork tx = .ok g) :
    FRAME_TX_INTRINSIC_COST + frameFloorGas fork (tx.frames.map fun f => f.data.size + 1).sum
        (tx.frames.map (proofFloorBytes fork)).sum ≤ g.calldataFloor := by
  obtain ⟨c, hc, -, hfloor⟩ := frameIntrinsicGas_ok h
  rw [hfloor]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (frameContentBytes_ge hc) _))) _) _

/-- The execution intrinsic gas does not depend on the fork. -/
theorem frameIntrinsicGas_execution_eq {fork1 fork2 : Fork} {tx : FrameTransaction}
    {g1 g2 : FrameIntrinsicGas}
    (h1 : frameIntrinsicGas fork1 tx = .ok g1) (h2 : frameIntrinsicGas fork2 tx = .ok g2) :
    g1.execution = g2.execution := by
  obtain ⟨-, -, he1, -⟩ := frameIntrinsicGas_ok h1
  obtain ⟨-, -, he2, -⟩ := frameIntrinsicGas_ok h2
  rw [he1, he2]

/-- The floor does not fall with the token price unless more bytes move from 64 gas to 48. -/
theorem frameIntrinsicGas_calldataFloor_mono {fork1 fork2 : Fork} {tx : FrameTransaction}
    {g1 g2 : FrameIntrinsicGas}
    -- Both gas computations succeed.
    (h1 : frameIntrinsicGas fork1 tx = .ok g1) (h2 : frameIntrinsicGas fork2 tx = .ok g2)
    -- The floor price of a token does not fall.
    (hle : txDataTokenFloor fork1 ≤ txDataTokenFloor fork2)
    -- From Glamsterdam at the first fork, the second fork gives the proof rate to no more bytes.
    (hproof : .glamsterdam ≤ fork1 →
      (tx.frames.map (proofFloorBytes fork2)).sum ≤ (tx.frames.map (proofFloorBytes fork1)).sum) :
    -- The second floor is at least the first.
    g1.calldataFloor ≤ g2.calldataFloor := by
  obtain ⟨c1, hc1, -, hf1⟩ := frameIntrinsicGas_ok h1
  obtain ⟨c2, hc2, -, hf2⟩ := frameIntrinsicGas_ok h2
  have hb1 := sum_proofFloorBytes_le_frameContentBytes fork1 hc1
  have hb2 := sum_proofFloorBytes_le_frameContentBytes fork2 hc2
  rw [hc2, Except.ok.injEq] at hc1
  subst c1
  rw [hf1, hf2]
  simp only [frameFloorGas, txDataTokenFloor, TX_DATA_TOKEN_STANDARD,
    PROOF_FLOOR_GAS_PER_BYTE] at hle ⊢
  by_cases hg : .glamsterdam ≤ fork1
  · have := hproof hg
    simp only [hg, ↓reduceIte] at hle ⊢
    split at hle <;> rename_i h <;> simp only [h, ↓reduceIte] <;> omega
  · -- Before Glamsterdam every byte costs 40 gas, below either Hegotá price.
    have early : ¬ .hegota ≤ fork1 :=
      fun h => hg (Nat.le_trans (by decide : Fork.glamsterdam ≤ .hegota) h)
    have hzero : (tx.frames.map (proofFloorBytes fork1)).sum = 0 := by
      have := sum_map_le (xs := tx.frames) (f := proofFloorBytes fork1) (high := 0)
        (fun f _ => by simp [proofFloorBytes_eq, early])
      omega
    simp only [hg, ↓reduceIte, hzero]
    split <;> omega

/-- The price of two groups of encoded frames is the sum of their prices. -/
private theorem frameFloorGas_add (fork : Fork) {c d p q : Nat} (hp : p ≤ c) (hq : q ≤ d) :
    frameFloorGas fork (c + d) (p + q) = frameFloorGas fork c p + frameFloorGas fork d q := by
  -- The two subtractions are exact, so the ordinary bytes add as well.
  simp only [frameFloorGas, show c + d - (p + q) = c - p + (d - q) by omega, Nat.mul_add]
  omega

/-- Appending frames adds their standard and floor charges and keeps the transaction base. -/
theorem frameIntrinsicGas_append_frames {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} (more : List Frame) {moreBytes : Nat}
    -- The new frames encode to `moreBytes` bytes.
    (hmore : frameContentBytes more = .ok moreBytes)
    -- The intrinsic gas of the transaction is `g`.
    (h : frameIntrinsicGas fork tx = .ok g) :
    -- With the new frames, each part of `g` rises by their price.
    frameIntrinsicGas fork { tx with frames := tx.frames ++ more } = .ok
      { execution := g.execution + FRAME_TX_PER_FRAME_COST * more.length
          + TX_VALUE_COST * (more.filter (paysTransfer tx)).length
          + TX_DATA_TOKEN_STANDARD * (more.map frameDataTokens).sum
        calldataFloor := g.calldataFloor +
          frameFloorGas fork moreBytes (more.map (proofFloorBytes fork)).sum } := by
  have hp : paysTransfer { tx with frames := tx.frames ++ more } = paysTransfer tx := rfl
  obtain ⟨c, hc, hexec, hfloor⟩ := frameIntrinsicGas_ok h
  have hcm : frameContentBytes (tx.frames ++ more) = .ok (c + moreBytes) := by
    rw [frameContentBytes_append, hc, hmore]
    rfl
  unfold frameIntrinsicGas
  simp only [hcm, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rw [hexec, hfloor, List.map_append (f := proofFloorBytes fork), List.sum_append,
    frameFloorGas_add fork (sum_proofFloorBytes_le_frameContentBytes fork hc)
      (sum_proofFloorBytes_le_frameContentBytes fork hmore)]
  -- Split the frame terms over the appended list, then regroup the sums.
  simp only [frameBaseGas, hp, List.length_append, List.filter_append,
    List.map_append, List.sum_append, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

end EthLib.Execution.Transactions
