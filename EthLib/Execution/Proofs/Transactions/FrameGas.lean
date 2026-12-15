module

public import EthLib.Execution.Transactions.FrameGas
import EthLib.Execution.Proofs.Transactions.Validity
import EthLib.Serialization.Proofs.Rlp.Bound

/-!
# Proofs: the intrinsic gas and call data floor of a frame transaction

Each priced byte counts for one to four standard tokens.

A proof byte after the claim counts four tokens, whatever its value.

The base gas covers the base price, the frames, the keyed nonces and at most one transfer per frame.

Each frame adds to the floor more encoded bytes than it has data bytes.

The execution gas does not depend on the fork.

The call data floor never falls as the floor price rises.

Source: [EIP-8141][eip-8141], [EIP-8250][eip-8250] and [EIP-7976][eip-7976].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#gas-accounting
[eip-8250]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-8250.md#transaction-payload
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
      ⟨size_le_calldataTokens (frame.data.extract 0 PROOF_CLAIM_LENGTH),
        calldataTokens_le_four_mul_size (frame.data.extract 0 PROOF_CLAIM_LENGTH)⟩
    have claimSize : (frame.data.extract 0 PROOF_CLAIM_LENGTH).size =
        min frame.data.size PROOF_CLAIM_LENGTH := by
      rw [ByteArray.size_extract]
      omega
    dsimp only [TX_DATA_TOKEN_STANDARD] at claimBounds ⊢
    omega
  · simp only [isProof, ↓reduceIte]
    exact ⟨size_le_calldataTokens frame.data, calldataTokens_le_four_mul_size frame.data⟩

/-- Two proof frames of equal length and equal claim prefix pay the same data tokens.

The proof bytes after the 64-byte claim are priced by length alone, independent of their values. -/
theorem frameDataTokens_eq_of_proof {f1 f2 : Frame}
    (hp1 : f1.mode = .proof) (hp2 : f2.mode = .proof) (hsize : f1.data.size = f2.data.size)
    (hclaim : f1.data.extract 0 PROOF_CLAIM_LENGTH = f2.data.extract 0 PROOF_CLAIM_LENGTH) :
    frameDataTokens f1 = frameDataTokens f2 := by
  simp only [frameDataTokens, hp1, hp2, ↓reduceIte, hsize, hclaim]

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
    FRAME_TX_INTRINSIC_COST + FRAME_TX_PER_FRAME_COST * tx.frames.length +
        KEYED_NONCE_ACCESS_COST * tx.nonceKeys.length ≤ frameBaseGas tx ∧
      frameBaseGas tx ≤
        FRAME_TX_INTRINSIC_COST +
          (FRAME_TX_PER_FRAME_COST + TX_VALUE_COST) * tx.frames.length +
          KEYED_NONCE_ACCESS_COST * tx.nonceKeys.length := by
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
    TX_DATA_TOKEN_STANDARD ≤ (gasSchedule fork).TX_DATA_TOKEN_FLOOR := by
  simp only [gasSchedule, TX_DATA_TOKEN_STANDARD]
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

/-- The intrinsic gas of a frame transaction, from the nonce bytes and the encoded frames. -/
theorem frameIntrinsicGas_ok {fork : Fork} {tx : FrameTransaction} {g : FrameIntrinsicGas}
    (h : frameIntrinsicGas fork tx = .ok g) :
    ∃ nonceData contentBytes, nonceCalldata fork tx = .ok nonceData ∧
      frameContentBytes tx.frames = .ok contentBytes ∧
      g.execution = frameBaseGas tx + TX_DATA_TOKEN_STANDARD *
        ((tx.frames.map frameDataTokens).sum + calldataTokens nonceData) ∧
      g.calldataFloor = floorBaseGas tx + (gasSchedule fork).TX_DATA_TOKEN_FLOOR *
        (TX_DATA_TOKEN_STANDARD * (contentBytes + nonceData.size)) := by
  unfold frameIntrinsicGas at h
  cases hn : nonceCalldata fork tx with
  | error e => simp [hn, bind, Except.bind] at h
  | ok nonceData =>
    cases hc : frameContentBytes tx.frames with
    | error e => simp [hn, hc, bind, Except.bind] at h
    | ok contentBytes =>
      simp only [hn, hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨nonceData, contentBytes, rfl, rfl, rfl, rfl⟩

/-- The call data floor is at least the floor base plus 4 floor tokens per frame data byte.

Each frame adds 4 floor tokens more, since it encodes to at least one byte more than its data. -/
theorem frameIntrinsicGas_calldataFloor_ge {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} (h : frameIntrinsicGas fork tx = .ok g) :
    floorBaseGas tx + (gasSchedule fork).TX_DATA_TOKEN_FLOOR *
        (TX_DATA_TOKEN_STANDARD * (tx.frames.map fun f => f.data.size + 1).sum) ≤
      g.calldataFloor := by
  obtain ⟨nd, c, -, hc, -, hfloor⟩ := frameIntrinsicGas_ok h
  rw [hfloor]
  -- The nonce bytes only add floor tokens.
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_trans (frameContentBytes_ge hc) (Nat.le_add_right _ _)))) _

/-- Two forks on the same side of the provisional fork price the same nonce bytes. -/
theorem nonceCalldata_congr {fork1 fork2 : Fork}
    (same : .provisional ≤ fork1 ↔ .provisional ≤ fork2) (tx : FrameTransaction) :
    nonceCalldata fork1 tx = nonceCalldata fork2 tx := by
  have e : (fork1 < .provisional) = (fork2 < .provisional) :=
    propext ⟨fun a => Nat.lt_of_not_le fun b => Nat.not_le.mpr a (same.mpr b),
      fun a => Nat.lt_of_not_le fun b => Nat.not_le.mpr a (same.mp b)⟩
  unfold nonceCalldata
  simp only [e]

/-- Before the provisional fork, the nonce fields are not priced. -/
theorem nonceCalldata_of_lt {fork : Fork} (early : fork < .provisional) (tx : FrameTransaction) :
    nonceCalldata fork tx = .ok .empty := by
  simp [nonceCalldata, early, pure, Except.pure]

/-- On one side of the provisional fork, the execution intrinsic gas does not depend on the fork.
-/
theorem frameIntrinsicGas_execution_eq {fork1 fork2 : Fork} {tx : FrameTransaction}
    {g1 g2 : FrameIntrinsicGas} (same : .provisional ≤ fork1 ↔ .provisional ≤ fork2)
    (h1 : frameIntrinsicGas fork1 tx = .ok g1) (h2 : frameIntrinsicGas fork2 tx = .ok g2) :
    g1.execution = g2.execution := by
  obtain ⟨n1, -, hn1, -, he1, -⟩ := frameIntrinsicGas_ok h1
  obtain ⟨n2, -, hn2, -, he2, -⟩ := frameIntrinsicGas_ok h2
  rw [nonceCalldata_congr same tx, hn2, Except.ok.injEq] at hn1
  rw [he1, he2, hn1]

/-- On one side of the provisional fork, the call data floor is monotone in the floor price. -/
theorem frameIntrinsicGas_calldataFloor_mono {fork1 fork2 : Fork} {tx : FrameTransaction}
    {g1 g2 : FrameIntrinsicGas} (same : .provisional ≤ fork1 ↔ .provisional ≤ fork2)
    (h1 : frameIntrinsicGas fork1 tx = .ok g1) (h2 : frameIntrinsicGas fork2 tx = .ok g2)
    (hle : (gasSchedule fork1).TX_DATA_TOKEN_FLOOR ≤ (gasSchedule fork2).TX_DATA_TOKEN_FLOOR) :
    g1.calldataFloor ≤ g2.calldataFloor := by
  obtain ⟨n1, c1, hn1, hc1, -, hf1⟩ := frameIntrinsicGas_ok h1
  obtain ⟨n2, c2, hn2, hc2, -, hf2⟩ := frameIntrinsicGas_ok h2
  rw [nonceCalldata_congr same tx, hn2, Except.ok.injEq] at hn1
  rw [hc2, Except.ok.injEq] at hc1
  rw [hf1, hf2, hn1, hc1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _

/-- Appending frames raises the intrinsic gas and call data floor by the price of those frames.

The floor rises by 4 floor tokens per encoded byte of the new frames.

The nonce terms and the base price stay the same. -/
theorem frameIntrinsicGas_append_frames {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} (more : List Frame) {moreBytes : Nat}
    (hmore : frameContentBytes more = .ok moreBytes)
    (h : frameIntrinsicGas fork tx = .ok g) :
    frameIntrinsicGas fork { tx with frames := tx.frames ++ more } = .ok
      { execution := g.execution + FRAME_TX_PER_FRAME_COST * more.length
          + TX_VALUE_COST * (more.filter (paysTransfer tx)).length
          + TX_DATA_TOKEN_STANDARD * (more.map frameDataTokens).sum
        calldataFloor := g.calldataFloor +
          (gasSchedule fork).TX_DATA_TOKEN_FLOOR * (TX_DATA_TOKEN_STANDARD * moreBytes) } := by
  -- The nonce fields and the sender are untouched, so the nonce data is the same.
  have hn : nonceCalldata fork { tx with frames := tx.frames ++ more } = nonceCalldata fork tx :=
    rfl
  have hp : paysTransfer { tx with frames := tx.frames ++ more } = paysTransfer tx := rfl
  have hfb : floorBaseGas { tx with frames := tx.frames ++ more } = floorBaseGas tx := rfl
  obtain ⟨d, c, hd, hc, hexec, hfloor⟩ := frameIntrinsicGas_ok h
  have hcm : frameContentBytes (tx.frames ++ more) = .ok (c + moreBytes) := by
    rw [frameContentBytes_append, hc, hmore]
    rfl
  unfold frameIntrinsicGas
  simp only [hn, hd, hcm, hfb, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rw [hexec, hfloor]
  -- Split the frame terms over the appended list, then regroup the sums.
  simp only [frameBaseGas, hp, List.length_append, List.filter_append,
    List.map_append, List.sum_append, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

/-- From the provisional fork, with nonce keys, a sequence other than the single-use one is priced.

Its gas is that of the same transaction with the single-use sequence, plus the price of `s`.

Its encoding `s` adds 4 gas per token to the execution gas and 4 floor tokens per byte to the floor.
-/
theorem frameIntrinsicGas_eq_singleUse_add {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} {s : ByteArray}
    (provisional : .provisional ≤ fork)
    (hkeys : tx.nonceKeys ≠ [])
    (hseq : tx.nonceSeq.toNat ≠ MAX_NONCE_SEQ)
    (hs : Serialization.Rlp.encode (Serialization.Rlp.Codec.toItem tx.nonceSeq) = .ok s)
    (h : frameIntrinsicGas fork { tx with nonceSeq := UInt64.ofNat MAX_NONCE_SEQ } = .ok g) :
    frameIntrinsicGas fork tx = .ok
      { execution := g.execution + TX_DATA_TOKEN_STANDARD * calldataTokens s
        calldataFloor := g.calldataFloor +
          (gasSchedule fork).TX_DATA_TOKEN_FLOOR * (TX_DATA_TOKEN_STANDARD * s.size) } := by
  have hnotlt : ¬fork < .provisional := Nat.not_lt.mpr provisional
  have hmax : (UInt64.ofNat MAX_NONCE_SEQ).toNat = MAX_NONCE_SEQ := by
    simp [MAX_NONCE_SEQ]
  have hne : tx.nonceKeys.isEmpty = false := by
    cases hk : tx.nonceKeys with
    | nil => exact absurd hk hkeys
    | cons _ _ => rfl
  -- Both transactions share every field except the sequence, so they share the base gas.
  have hb : frameBaseGas { tx with nonceSeq := UInt64.ofNat MAX_NONCE_SEQ } = frameBaseGas tx :=
    rfl
  have hfb : floorBaseGas { tx with nonceSeq := UInt64.ofNat MAX_NONCE_SEQ } = floorBaseGas tx :=
    rfl
  unfold frameIntrinsicGas at h ⊢
  unfold nonceCalldata at h ⊢
  simp only [hnotlt, ↓reduceIte, hne, hmax, hseq, Bool.not_false, Bool.true_and, decide_true,
    decide_false, hs] at h ⊢
  cases hk : Serialization.Rlp.encode (Serialization.Rlp.Codec.toItem tx.nonceKeys) with
  | error e => simp [hk, bind, Except.bind] at h
  | ok k =>
    -- Both transactions have the same frames, so the same encoded frame bytes.
    cases hc : frameContentBytes tx.frames with
    | error e => simp [hk, hc, bind, Except.bind, pure, Except.pure] at h
    | ok c =>
      simp only [hk, hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h ⊢
      subst h
      rw [hb, hfb]
      simp only [Bool.false_eq_true, ite_false, calldataTokens_append, ByteArray.size_append,
        Nat.mul_add, Nat.add_assoc]

end EthLib.Execution.Transactions
