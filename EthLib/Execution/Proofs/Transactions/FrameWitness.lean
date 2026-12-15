module

public import EthLib.Execution.Evm.FrameContext
public import EthLib.Execution.Transactions.FrameInclusion
import EthLib.Base.Proofs.Bytes
import EthLib.Execution.Proofs.Transactions.FrameGas

/-!
# Proofs: replacing the proof bytes of a frame transaction

The signature hash covers the claim of a proof frame and the length of its proof, not the proof.

So new proof bytes of the same length keep the static checks and the block inclusion result.

They also keep `HASCLAIM`, `TXPARAM`, `FRAMEPARAM` and the data that frames can read.

The transaction hash and the proof verification still read the proof bytes.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#signature-hash
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions

/-- The frame with new data if it is a proof frame, else the frame unchanged. -/
def replaceProofData (data : Frame → ByteArray) (f : Frame) : Frame :=
  if f.mode = .proof then { f with data := data f } else f

/-- The new data of each proof frame has its length and its claim. -/
def ProofDataKeepsClaim (data : Frame → ByteArray) (frames : List Frame) : Prop :=
  ∀ f ∈ frames, f.mode = .proof →
    (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH

private theorem replaceProofData_fields (data : Frame → ByteArray) (f : Frame) :
    (replaceProofData data f).mode = f.mode ∧
      (replaceProofData data f).flags = f.flags ∧
      (replaceProofData data f).target = f.target ∧
      (replaceProofData data f).limits = f.limits ∧
      (replaceProofData data f).value = f.value := by
  unfold replaceProofData
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem replaceProofData_shape {data : Frame → ByteArray} {f : Frame}
    (hshape : f.mode = .proof →
      (data f).size = f.data.size ∧
        (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    (replaceProofData data f).data.size = f.data.size ∧
      (replaceProofData data f).data.extract 0 PROOF_CLAIM_LENGTH =
        f.data.extract 0 PROOF_CLAIM_LENGTH := by
  unfold replaceProofData
  split
  · rename_i h
    exact hshape h
  · exact ⟨rfl, rfl⟩

private theorem claimWord_congr {a b : ByteArray}
    (hp : a.extract 0 PROOF_CLAIM_LENGTH = b.extract 0 PROOF_CLAIM_LENGTH)
    {offset : Nat} (hoffset : offset + 32 ≤ PROOF_CLAIM_LENGTH) :
    claimWord a offset = claimWord b offset := by
  have h := congrArg (fun bytes : ByteArray => bytes.extract offset (offset + 32)) hp
  rw [ByteArray.extract_extract, ByteArray.extract_extract] at h
  simp only [Nat.zero_add, Nat.min_eq_left hoffset] at h
  simp only [claimWord, h]

/-- New data of the same length and claim in a proof frame keeps its elided item. -/
theorem elidedFrameItem_eq_of_proofData {f : Frame} {data : ByteArray}
    (hmode : f.mode = .proof) (hsize : data.size = f.data.size)
    (hclaim : data.extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    elidedFrameItem { f with data } = elidedFrameItem f := by
  simp only [elidedFrameItem, hmode, ite_true, ByteArray.size_extract, Nat.min_self, hsize, hclaim]
  simp only [Frame.itemWith, hmode]

private theorem replaceProofData_elided {data : Frame → ByteArray} {f : Frame}
    (hshape : f.mode = .proof →
      (data f).size = f.data.size ∧
        (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    elidedFrameItem (replaceProofData data f) = elidedFrameItem f := by
  unfold replaceProofData
  split
  · rename_i h
    exact elidedFrameItem_eq_of_proofData h (hshape h).1 (hshape h).2
  · rfl

private theorem map_replaceProofData_congr {α : Type} {data : Frame → ByteArray}
    {frames : List Frame} {read : Frame → α}
    (h : ∀ f ∈ frames, read (replaceProofData data f) = read f) :
    (frames.map (replaceProofData data)).map read = frames.map read := by
  rw [List.map_map]
  exact List.map_congr_left h

/-- New proof bytes of the same length and claim keep the signature hash. -/
theorem frameSignatureHash_replaceProofData {tx : FrameTransaction} {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data tx.frames) :
    frameSignatureHash { tx with frames := tx.frames.map (replaceProofData data) } =
      frameSignatureHash tx := by
  have hframes := map_replaceProofData_congr (read := elidedFrameItem)
    (fun f hf => replaceProofData_elided (hshape f hf))
  unfold frameSignatureHash FrameTransaction.itemWith
  rw [hframes]

private theorem frameIntrinsicGas_replaceProofData (fork : Fork) {tx : FrameTransaction}
    {data : Frame → ByteArray} (hshape : ProofDataKeepsClaim data tx.frames) :
    frameIntrinsicGas fork { tx with frames := tx.frames.map (replaceProofData data) } =
      frameIntrinsicGas fork tx := by
  have htokens := map_replaceProofData_congr (data := data) (frames := tx.frames)
    (read := frameDataTokens) (fun f hf => by
    unfold replaceProofData
    split
    · rename_i h
      obtain ⟨hsize, hprefix⟩ := hshape f hf h
      exact frameDataTokens_eq_of_proof h h hsize hprefix
    · rfl)
  have htransferLen :
      ((tx.frames.map (replaceProofData data)).filter (paysTransfer tx)).length =
      (tx.frames.filter (paysTransfer tx)).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
    apply List.countP_congr
    intro f _
    obtain ⟨_, _, htarget, _, hvalue⟩ := replaceProofData_fields data f
    simp only [Function.comp_apply, paysTransfer, htarget, hvalue]
  -- Each frame keeps the length of its encoding, so the floor keeps its bytes.
  have hcontent : frameContentBytes (tx.frames.map (replaceProofData data)) =
      frameContentBytes tx.frames := by
    apply frameContentBytes_congr
    apply map_replaceProofData_congr
    intro f hf
    unfold replaceProofData
    split
    · rename_i h
      obtain ⟨hsize, hprefix⟩ := hshape f hf h
      apply encode_frame_size_withData hsize
      -- A single byte lies within the claim, so the same claim gives the same byte.
      by_cases hone : f.data.size = 1
      · have hclaim : (1 : Nat) ≤ PROOF_CLAIM_LENGTH := by decide
        -- A slice up to past the end is the whole array.
        have whole : ∀ b : ByteArray, b.size ≤ PROOF_CLAIM_LENGTH →
            b.extract 0 PROOF_CLAIM_LENGTH = b := fun b fits => by
          rw [← Nat.max_eq_left fits]
          exact ByteArray.extract_zero_max_size
        rw [whole (data f) (by omega), whole f.data (by omega)] at hprefix
        rw [hprefix]
      · simp [Serialization.Rlp.isSingleLowByte, hsize, hone]
    · rfl
  have hn : nonceCalldata fork { tx with frames := tx.frames.map (replaceProofData data) } =
      nonceCalldata fork tx := rfl
  have hpay : paysTransfer { tx with frames := tx.frames.map (replaceProofData data) } =
      paysTransfer tx := rfl
  unfold frameIntrinsicGas frameBaseGas floorBaseGas
  simp only [hn, List.length_map, htokens, hpay, htransferLen, hcontent]

private theorem replaceProofData_at {α : Type} (data : Frame → ByteArray)
    (frames : List Frame) (read : Frame → α)
    (hread : ∀ f ∈ frames, read (replaceProofData data f) = read f) (i : Nat) :
    ((frames.map (replaceProofData data))[i]?).map read = (frames[i]?).map read := by
  rw [← List.getElem?_map, ← List.getElem?_map, map_replaceProofData_congr hread]

private theorem replaceProofData_batch (data : Frame → ByteArray) (frames : List Frame)
    (i : Nat) :
    inAtomicBatch (frames.map (replaceProofData data)) i = inAtomicBatch frames i := by
  have hflag (j : Nat) : ((frames.map (replaceProofData data))[j]?).any
      (fun f => f.flags.atomicBatch) = (frames[j]?).any (fun f => f.flags.atomicBatch) := by
    rw [List.getElem?_map]
    cases frames[j]? with
    | none => rfl
    | some f =>
      exact congrArg FrameFlags.atomicBatch (replaceProofData_fields data f).2.1
  simp only [inAtomicBatch, hflag]

private theorem validateFrame_replaceProofData {tx : FrameTransaction}
    {data : Frame → ByteArray} {f : Frame}
    (hshape : f.mode = .proof →
      (data f).size = f.data.size ∧
        (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH)
    (i : Nat) (seenAssert seenExpiry : Bool) :
    validateFrame { tx with frames := tx.frames.map (replaceProofData data) } i
        (replaceProofData data f) seenAssert seenExpiry =
      validateFrame tx i f seenAssert seenExpiry := by
  obtain ⟨hm, hf, ht, hl, hv⟩ := replaceProofData_fields data f
  obtain ⟨hs, hp⟩ := replaceProofData_shape hshape
  have hk := claimWord_congr hp (offset := 0) (by decide)
  have hmode := replaceProofData_at data tx.frames Frame.mode
    (fun f _ => (replaceProofData_fields data f).1)
  -- The proof prefix rule reads the mode of the previous frame, the batch rule that of the next.
  unfold validateFrame
  simp only [ensure, hm, hf, ht, hl, hv, hs, hk, hmode, replaceProofData_batch]
  rw [List.getElem?_map]
  cases hnext : tx.frames[i + 1]? with
  | none => rfl
  | some next => simp only [Option.map_some, (replaceProofData_fields data next).1]

private theorem validateFrames_replaceProofData {tx : FrameTransaction}
    {data : Frame → ByteArray} {frames : List Frame} (hshape : ProofDataKeepsClaim data frames)
    (i total : Nat) (seenAssert seenExpiry : Bool) :
    validateFrames { tx with frames := tx.frames.map (replaceProofData data) }
        (frames.map (replaceProofData data)) i total seenAssert seenExpiry =
      validateFrames tx frames i total seenAssert seenExpiry := by
  induction frames generalizing i total seenAssert seenExpiry with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons, validateFrames, ensure,
      (replaceProofData_fields data f).2.2.2.1,
      validateFrame_replaceProofData (hshape f (List.mem_cons_self ..)),
      ih (fun f hf => hshape f (List.mem_cons_of_mem _ hf))]

private theorem replaceProofData_gasLimits (tx : FrameTransaction)
    (data : Frame → ByteArray) :
    let tx2 := { tx with frames := tx.frames.map (replaceProofData data) }
    executionLimits tx2 = executionLimits tx ∧ stateLimits tx2 = stateLimits tx := by
  have hexec := map_replaceProofData_congr (data := data) (frames := tx.frames)
    (read := fun f => f.limits.execution.toNat)
    (fun f _ => congrArg (fun limits => limits.execution.toNat)
      (replaceProofData_fields data f).2.2.2.1)
  have hstate := map_replaceProofData_congr (data := data) (frames := tx.frames)
    (read := fun f => f.limits.state.toNat)
    (fun f _ => congrArg (fun limits => limits.state.toNat)
      (replaceProofData_fields data f).2.2.2.1)
  exact ⟨congrArg List.sum hexec, congrArg List.sum hstate⟩

private theorem validateFrameTransaction_replaceProofData (fork : Fork)
    {tx : FrameTransaction} {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data tx.frames) :
    validateFrameTransaction fork
        { tx with frames := tx.frames.map (replaceProofData data) } =
      validateFrameTransaction fork tx := by
  obtain ⟨hexec, hstate⟩ := replaceProofData_gasLimits tx data
  -- The fork of the transaction depends on whether an assertion frame occurs.
  have hfork :
      ({ tx with frames := tx.frames.map (replaceProofData data) } :
        FrameTransaction).fork = tx.fork := by
    unfold FrameTransaction.fork
    have hany : (tx.frames.map (replaceProofData data)).any (·.mode == .assert) =
        tx.frames.any (·.mode == .assert) := by
      rw [List.any_map]
      refine List.any_congr rfl fun f => ?_
      simp only [Function.comp_apply, (replaceProofData_fields data f).1]
    rw [hany]
  unfold validateFrameTransaction
  simp only [ensure, List.length_map, hfork, validateFrames_replaceProofData hshape,
    frameSignatureHash_replaceProofData hshape,
    frameIntrinsicGas_replaceProofData fork hshape, hexec, hstate]

/-- New proof bytes of the same length and claim keep the static checks. -/
theorem checkFrameTransaction_replaceProofData (fork : Fork) (chainId : UInt64)
    {tx : FrameTransaction} {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data tx.frames) :
    checkFrameTransaction fork chainId
        { tx with frames := tx.frames.map (replaceProofData data) } =
      checkFrameTransaction fork chainId tx := by
  unfold checkFrameTransaction
  rw [validateFrameTransaction_replaceProofData fork hshape]

/-- New proof bytes of the same length and claim keep the block inclusion result.

It is the same error, or the same validation, fees, nonce and state with its reads. -/
theorem checkFrameInclusion_replaceProofData {fork : Fork} (chainId : UInt64)
    (block : BlockEnvironment fork) (used : BlockGas)
    (state : EthLib.Execution.State.TransactionState)
    {tx : FrameTransaction} {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data tx.frames) :
    checkFrameInclusion chainId block used state
        { tx with frames := tx.frames.map (replaceProofData data) } =
      checkFrameInclusion chainId block used state tx := by
  obtain ⟨hexec, hstate⟩ := replaceProofData_gasLimits tx data
  have hfees : frameFees { tx with frames := tx.frames.map (replaceProofData data) } =
      frameFees tx := rfl
  have hnonce (s : EthLib.Execution.State.TransactionState) :
      checkNonceSet s { tx with frames := tx.frames.map (replaceProofData data) } =
        checkNonceSet s tx := rfl
  have hblobs : EthLib.Execution.Fees.BlobBaseFee.calculateTotalBlobGas
      (.frame { tx with frames := tx.frames.map (replaceProofData data) }) =
      EthLib.Execution.Fees.BlobBaseFee.calculateTotalBlobGas (.frame tx) := rfl
  unfold checkFrameInclusion frameReservations
  rw [checkFrameTransaction_replaceProofData fork chainId hshape]
  simp only [hexec, hstate, hfees, hnonce, hblobs]

/-- With new proof bytes, an included transaction gets its environment with the new frames.

So the signature hash in it is the one that inclusion checked for both transactions. -/
theorem FrameIncluded.env_replaceProofData {fork : Fork} (included : FrameIncluded fork)
    (tx : FrameTransaction) (data : Frame → ByteArray) :
    included.env { tx with frames := tx.frames.map (replaceProofData data) } =
      { included.env tx with tx := { tx with frames := tx.frames.map (replaceProofData data) } } :=
  rfl

/-- New proof bytes of the same length and claim keep every answer of `HASCLAIM`. -/
theorem hasClaim_replaceProofData (env : FrameTxEnv) {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data env.tx.frames) (verifier key msg : U256) :
    FrameTxEnv.hasClaim
        { env with tx := { env.tx with frames := env.tx.frames.map (replaceProofData data) } }
        verifier key msg =
      env.hasClaim verifier key msg := by
  let test := fun f : Frame =>
    decide (f.mode = .proof) && decide ((env.tx.resolveTarget f).toU256 = verifier) &&
      let (k, m, _) := f.resolveClaim (U256.fromBeBytes env.signatureHash)
      decide (k = key) && decide (m = msg)
  change (env.tx.frames.map (replaceProofData data)).any test = env.tx.frames.any test
  rw [List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro f
  apply and_congr_right
  intro hmem
  obtain ⟨hm, _, ht, _, _⟩ := replaceProofData_fields data f
  have hp := (replaceProofData_shape (hshape f hmem)).2
  have hk := claimWord_congr hp (offset := 0) (by decide)
  have hmsg := claimWord_congr hp (offset := 32) (by decide)
  have htest : test (replaceProofData data f) = test f := by
    simp only [test, hm, FrameTransaction.resolveTarget, ht, Frame.resolveClaim, hk, hmsg]
    rfl
  rw [Function.comp_apply, htest]

/-- New data in proof frames keeps every answer of `TXPARAM`, at one signature hash.

`TXPARAM` reads the number of frames and the signature hash, never the data of a frame. -/
theorem txParam_replaceProofData (fork : Fork) (view : FrameView) (data : Frame → ByteArray)
    (pool : Nat) (param : U256) :
    FrameTxEnv.txParam fork
        { view with env := { view.env with
          tx := { view.env.tx with frames := view.env.tx.frames.map (replaceProofData data) } } }
        pool param =
      FrameTxEnv.txParam fork view pool param := by
  simp only [FrameTxEnv.txParam, List.length_map]

/-- New proof bytes of the same length and claim keep every answer of `FRAMEPARAM`. -/
theorem frameParam_replaceProofData (view : FrameView) {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data view.env.tx.frames) (st : FrameTxState)
    (index param : U256) :
    FrameTxEnv.frameParam
        { view with env := { view.env with
          tx := { view.env.tx with frames := view.env.tx.frames.map (replaceProofData data) } } }
        st index param =
      FrameTxEnv.frameParam view st index param := by
  unfold FrameTxEnv.frameParam
  simp only [List.getElem?_map]
  cases hget : view.env.tx.frames[index.toNat]? with
  | none => rfl
  | some f =>
    have hmem : f ∈ view.env.tx.frames := List.mem_of_getElem? hget
    obtain ⟨hm, hf, ht, hl, hv⟩ := replaceProofData_fields data f
    have hs := (replaceProofData_shape (hshape f hmem)).1
    have htarget :
        ({ view.env.tx with
            frames := view.env.tx.frames.map (replaceProofData data) } :
          FrameTransaction).resolveTarget (replaceProofData data f) =
          view.env.tx.resolveTarget f := by
      simp only [FrameTransaction.resolveTarget, ht]
    simp only [Option.map_some, bind, Option.bind, hm, hf, htarget, hl, hv, hs]

/-- New data in proof frames keeps the data that `FRAMEDATALOAD` and `FRAMEDATACOPY` read. -/
theorem frameData_replaceProofData (view : FrameView) (data : Frame → ByteArray)
    (index : U256) :
    FrameTxEnv.frameData
        { view with env := { view.env with
          tx := { view.env.tx with frames := view.env.tx.frames.map (replaceProofData data) } } }
        index =
      FrameTxEnv.frameData view index := by
  unfold FrameTxEnv.frameData FrameView.frame?
  simp only [List.getElem?_map]
  cases hcurrent : view.env.tx.frames[view.index]? with
  | none => rfl
  | some current =>
    have hcurrentMode := (replaceProofData_fields data current).1
    simp only [Option.map_some, bind, Option.bind, hcurrentMode]
    by_cases hmode : current.mode = .proof
    · simp only [hmode, ite_true]
    · simp only [hmode, ite_false]
      cases view.env.tx.frames[index.toNat]? with
      | none => rfl
      | some f =>
        simp only [Option.map_some, (replaceProofData_fields data f).1]
        by_cases htarget : f.mode = .proof
        · simp only [htarget, ite_true]
        · simp only [replaceProofData, htarget, ↓reduceIte]

end EthLib.Execution.Transactions
