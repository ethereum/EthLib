module

public import EthLib.Execution.Evm.FrameContext
public import EthLib.Execution.Transactions.FrameInclusion

/-!
# Proofs: uncommitted witness substitution in EIP-8141

Replacing uncommitted proof witness bytes of equal length preserves static transaction checks.

Block inclusion validation returns the same result, including the state and recorded reads.

Every frame observes the same parameters, claim matches, and visible frame data.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions

private def replaceUncommittedData (newData : Frame → ByteArray) (f : Frame) : Frame :=
  if f.mode = .proof then { f with data := newData f } else f

private theorem replaceUncommittedData_fields (newData : Frame → ByteArray) (f : Frame) :
    (replaceUncommittedData newData f).mode = f.mode ∧
      (replaceUncommittedData newData f).flags = f.flags ∧
      (replaceUncommittedData newData f).target = f.target ∧
      (replaceUncommittedData newData f).limits = f.limits ∧
      (replaceUncommittedData newData f).value = f.value := by
  unfold replaceUncommittedData
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem replaceUncommittedData_shape {newData : Frame → ByteArray} {f : Frame}
    (hshape : f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    (replaceUncommittedData newData f).data.size = f.data.size ∧
      (replaceUncommittedData newData f).data.extract 0 PROOF_CLAIM_LENGTH =
        f.data.extract 0 PROOF_CLAIM_LENGTH := by
  unfold replaceUncommittedData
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

private theorem replaceUncommittedData_elided {newData : Frame → ByteArray} {f : Frame}
    (hshape : f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    elidedFrameItem (replaceUncommittedData newData f) = elidedFrameItem f := by
  unfold replaceUncommittedData
  split
  · rename_i h
    obtain ⟨hsize, hprefix⟩ := hshape h
    simp only [elidedFrameItem, h, ↓reduceIte, ByteArray.size_extract, Nat.min_self, hsize,
      hprefix]
    unfold Frame.itemWith
    rw [h]
  · rfl

private theorem map_replaceUncommittedData_congr {α : Type} {newData : Frame → ByteArray}
    {frames : List Frame} {read : Frame → α}
    (h : ∀ f ∈ frames, read (replaceUncommittedData newData f) = read f) :
    (frames.map (replaceUncommittedData newData)).map read = frames.map read := by
  rw [List.map_map]
  exact List.map_congr_left h

private theorem replaceUncommittedData_signatureHash {tx : FrameTransaction}
    {newData : Frame → ByteArray}
    (hshape : ∀ f ∈ tx.frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    frameSignatureHash { tx with frames := tx.frames.map (replaceUncommittedData newData) } =
      frameSignatureHash tx := by
  have hframes := map_replaceUncommittedData_congr (read := elidedFrameItem)
    (fun f hf => replaceUncommittedData_elided (hshape f hf))
  unfold frameSignatureHash FrameTransaction.itemWith
  rw [hframes]

private theorem replaceUncommittedData_intrinsicGas (fork : Fork) {tx : FrameTransaction}
    {newData : Frame → ByteArray}
    (hshape : ∀ f ∈ tx.frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    frameIntrinsicGas fork { tx with frames := tx.frames.map (replaceUncommittedData newData) } =
      frameIntrinsicGas fork tx := by
  have hsize := map_replaceUncommittedData_congr (read := fun f => f.data.size)
    (fun f hf => (replaceUncommittedData_shape (hshape f hf)).1)
  have htokens := map_replaceUncommittedData_congr (newData := newData) (frames := tx.frames)
    (read := frameDataTokens) (fun f hf => by
    unfold replaceUncommittedData
    split
    · rename_i h
      obtain ⟨hsize, hprefix⟩ := hshape f hf h
      simp only [frameDataTokens, h, ↓reduceIte, hsize, hprefix]
    · rfl)
  have htransferLen :
      ((tx.frames.map (replaceUncommittedData newData)).filter (paysTransfer tx)).length =
      (tx.frames.filter (paysTransfer tx)).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
    apply List.countP_congr
    intro f _
    obtain ⟨_, _, htarget, _, hvalue⟩ := replaceUncommittedData_fields newData f
    simp only [Function.comp_apply, paysTransfer, htarget, hvalue]
  unfold frameIntrinsicGas frameBaseGas
  change (do
    let n ← nonceCalldata fork tx
    pure _) = (do
    let n ← nonceCalldata fork tx
    pure _)
  have hpay : paysTransfer { tx with frames := tx.frames.map (replaceUncommittedData newData) } =
      paysTransfer tx := rfl
  simp only [List.length_map, hsize, htokens, hpay, htransferLen]

private theorem replaceUncommittedData_at {α : Type} (newData : Frame → ByteArray)
    (frames : List Frame) (read : Frame → α)
    (hread : ∀ f ∈ frames, read (replaceUncommittedData newData f) = read f) (i : Nat) :
    ((frames.map (replaceUncommittedData newData))[i]?).map read = (frames[i]?).map read := by
  rw [← List.getElem?_map, ← List.getElem?_map, map_replaceUncommittedData_congr hread]

private theorem replaceUncommittedData_batch (newData : Frame → ByteArray) (frames : List Frame)
    (i : Nat) :
    inAtomicBatch (frames.map (replaceUncommittedData newData)) i = inAtomicBatch frames i := by
  have hflag (j : Nat) : ((frames.map (replaceUncommittedData newData))[j]?).any
      (fun f => f.flags.atomicBatch) = (frames[j]?).any (fun f => f.flags.atomicBatch) := by
    rw [List.getElem?_map]
    cases frames[j]? with
    | none => rfl
    | some f =>
      exact congrArg FrameFlags.atomicBatch (replaceUncommittedData_fields newData f).2.1
  simp only [inAtomicBatch, hflag]

private theorem validateFrame_replaceUncommittedData {tx : FrameTransaction}
    {newData : Frame → ByteArray} {f : Frame}
    (hshape : f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH)
    (i : Nat) (seenAssert seenExpiry : Bool) :
    validateFrame { tx with frames := tx.frames.map (replaceUncommittedData newData) } i
        (replaceUncommittedData newData f) seenAssert seenExpiry =
      validateFrame tx i f seenAssert seenExpiry := by
  obtain ⟨hm, hf, ht, hl, hv⟩ := replaceUncommittedData_fields newData f
  obtain ⟨hs, hp⟩ := replaceUncommittedData_shape hshape
  have hk := claimWord_congr hp (offset := 0) (by decide)
  have hmode := replaceUncommittedData_at newData tx.frames Frame.mode
    (fun f _ => (replaceUncommittedData_fields newData f).1)
  unfold validateFrame
  simp only [ensure, hm, hf, ht, hl, hv, hs, hk, hmode, replaceUncommittedData_batch]
  rw [List.getElem?_map]
  cases hnext : tx.frames[i + 1]? with
  | none => rfl
  | some next => simp only [Option.map_some, (replaceUncommittedData_fields newData next).1]

private theorem validateFrames_replaceUncommittedData {tx : FrameTransaction}
    {newData : Frame → ByteArray} {frames : List Frame}
    (hshape : ∀ f ∈ frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH)
    (i total : Nat) (seenAssert seenExpiry : Bool) :
    validateFrames { tx with frames := tx.frames.map (replaceUncommittedData newData) }
        (frames.map (replaceUncommittedData newData)) i total seenAssert seenExpiry =
      validateFrames tx frames i total seenAssert seenExpiry := by
  induction frames generalizing i total seenAssert seenExpiry with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons, validateFrames, ensure,
      (replaceUncommittedData_fields newData f).2.2.2.1,
      validateFrame_replaceUncommittedData (hshape f (List.mem_cons_self ..)),
      ih (fun f hf => hshape f (List.mem_cons_of_mem _ hf))]

private theorem replaceUncommittedData_gasLimits (tx : FrameTransaction)
    (newData : Frame → ByteArray) :
    let tx2 := { tx with frames := tx.frames.map (replaceUncommittedData newData) }
    executionLimits tx2 = executionLimits tx ∧ stateLimits tx2 = stateLimits tx := by
  have hexec := map_replaceUncommittedData_congr (newData := newData) (frames := tx.frames)
    (read := fun f => f.limits.execution.toNat)
    (fun f _ => congrArg (fun limits => limits.execution.toNat)
      (replaceUncommittedData_fields newData f).2.2.2.1)
  have hstate := map_replaceUncommittedData_congr (newData := newData) (frames := tx.frames)
    (read := fun f => f.limits.state.toNat)
    (fun f _ => congrArg (fun limits => limits.state.toNat)
      (replaceUncommittedData_fields newData f).2.2.2.1)
  exact ⟨congrArg List.sum hexec, congrArg List.sum hstate⟩

private theorem validateFrameTransaction_replaceUncommittedData (fork : Fork)
    {tx : FrameTransaction} {newData : Frame → ByteArray}
    (hshape : ∀ f ∈ tx.frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    validateFrameTransaction fork
        { tx with frames := tx.frames.map (replaceUncommittedData newData) } =
      validateFrameTransaction fork tx := by
  obtain ⟨hexec, hstate⟩ := replaceUncommittedData_gasLimits tx newData
  have hfork :
      ({ tx with frames := tx.frames.map (replaceUncommittedData newData) } :
        FrameTransaction).fork = tx.fork := by
    unfold FrameTransaction.fork
    have hany : (tx.frames.map (replaceUncommittedData newData)).any (·.mode == .assert) =
        tx.frames.any (·.mode == .assert) := by
      rw [List.any_map]
      refine List.any_congr rfl fun f => ?_
      simp only [Function.comp_apply, (replaceUncommittedData_fields newData f).1]
    rw [hany]
  unfold validateFrameTransaction
  simp only [ensure, List.length_map, hfork, validateFrames_replaceUncommittedData hshape,
    replaceUncommittedData_signatureHash hshape,
    replaceUncommittedData_intrinsicGas fork hshape, hexec, hstate]

private theorem replaceUncommittedData_frameParam (view : FrameView) (newData : Frame → ByteArray)
    (hshape : ∀ f ∈ view.env.tx.frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH)
    (st : FrameTxState) (index param : U256) :
    let tx := { view.env.tx with frames := view.env.tx.frames.map (replaceUncommittedData newData) }
    let view2 := { view with env := { view.env with tx } }
    FrameTxEnv.frameParam view2 st index param = FrameTxEnv.frameParam view st index param := by
  dsimp only
  unfold FrameTxEnv.frameParam
  simp only [List.getElem?_map]
  cases hget : view.env.tx.frames[index.toNat]? with
  | none => rfl
  | some f =>
    have hmem : f ∈ view.env.tx.frames := List.mem_of_getElem? hget
    obtain ⟨hm, hf, ht, hl, hv⟩ := replaceUncommittedData_fields newData f
    have hs := (replaceUncommittedData_shape (hshape f hmem)).1
    have htarget :
        ({ view.env.tx with
            frames := view.env.tx.frames.map (replaceUncommittedData newData) } :
          FrameTransaction).resolveTarget (replaceUncommittedData newData f) =
          view.env.tx.resolveTarget f := by
      simp only [FrameTransaction.resolveTarget, ht]
    simp only [Option.map_some, bind, Option.bind, hm, hf, htarget, hl, hv, hs]

private theorem replaceUncommittedData_frameData (view : FrameView) (newData : Frame → ByteArray)
    (index : U256) :
    let tx := { view.env.tx with frames := view.env.tx.frames.map (replaceUncommittedData newData) }
    let view2 := { view with env := { view.env with tx } }
    FrameTxEnv.frameData view2 index = FrameTxEnv.frameData view index := by
  dsimp only
  unfold FrameTxEnv.frameData FrameView.frame?
  simp only [List.getElem?_map]
  cases hcurrent : view.env.tx.frames[view.index]? with
  | none => rfl
  | some current =>
    have hcurrentMode := (replaceUncommittedData_fields newData current).1
    simp only [Option.map_some, bind, Option.bind, hcurrentMode]
    by_cases hmode : current.mode = .proof
    · simp only [hmode, ite_true]
    · simp only [hmode, ite_false]
      cases view.env.tx.frames[index.toNat]? with
      | none => rfl
      | some f =>
        simp only [Option.map_some, (replaceUncommittedData_fields newData f).1]
        by_cases htarget : f.mode = .proof
        · simp only [htarget, ite_true]
        · simp only [replaceUncommittedData, htarget, ↓reduceIte]

private theorem replaceUncommittedData_hasClaim (env : FrameTxEnv) (newData : Frame → ByteArray)
    (hshape : ∀ f ∈ env.tx.frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH)
    (verifier key msg : U256) :
    let tx := { env.tx with frames := env.tx.frames.map (replaceUncommittedData newData) }
    let env2 := { env with tx }
    env2.hasClaim verifier key msg = env.hasClaim verifier key msg := by
  let test := fun f : Frame =>
    decide (f.mode = .proof) && decide ((env.tx.resolveTarget f).toU256 = verifier) &&
      let (k, m, _) := f.resolveClaim (U256.fromBeBytes env.signatureHash)
      decide (k = key) && decide (m = msg)
  change (env.tx.frames.map (replaceUncommittedData newData)).any test = env.tx.frames.any test
  rw [List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro f
  apply and_congr_right
  intro hmem
  obtain ⟨hm, _, ht, _, _⟩ := replaceUncommittedData_fields newData f
  have hp := (replaceUncommittedData_shape (hshape f hmem)).2
  have hk := claimWord_congr hp (offset := 0) (by decide)
  have hmsg := claimWord_congr hp (offset := 32) (by decide)
  have htest : test (replaceUncommittedData newData f) = test f := by
    simp only [test, hm, FrameTransaction.resolveTarget, ht, Frame.resolveClaim, hk, hmsg]
    rfl
  rw [Function.comp_apply, htest]

private theorem checkFrameTransaction_replaceUncommittedData (fork : Fork) (chainId : UInt64)
    {tx : FrameTransaction} {newData : Frame → ByteArray}
    (hshape : ∀ f ∈ tx.frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    checkFrameTransaction fork chainId
        { tx with frames := tx.frames.map (replaceUncommittedData newData) } =
      checkFrameTransaction fork chainId tx := by
  unfold checkFrameTransaction
  rw [validateFrameTransaction_replaceUncommittedData fork hshape]

private theorem checkFrameInclusion_replaceUncommittedData {fork : Fork} (chainId : UInt64)
    (block : BlockEnvironment fork) (used : BlockGas)
    (state : EthLib.Execution.State.TransactionState)
    {tx : FrameTransaction} {newData : Frame → ByteArray}
    (hshape : ∀ f ∈ tx.frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    let tx2 := { tx with frames := tx.frames.map (replaceUncommittedData newData) }
    checkFrameInclusion chainId block used state tx2 =
      checkFrameInclusion chainId block used state tx := by
  dsimp only
  obtain ⟨hexec, hstate⟩ := replaceUncommittedData_gasLimits tx newData
  have hfees : frameFees { tx with frames := tx.frames.map (replaceUncommittedData newData) } =
      frameFees tx := rfl
  have hnonce (s : EthLib.Execution.State.TransactionState) :
      checkNonceSet s { tx with frames := tx.frames.map (replaceUncommittedData newData) } =
        checkNonceSet s tx := rfl
  have hblobs : EthLib.Execution.Fees.BlobBaseFee.calculateTotalBlobGas
      (.frame { tx with frames := tx.frames.map (replaceUncommittedData newData) }) =
      EthLib.Execution.Fees.BlobBaseFee.calculateTotalBlobGas (.frame tx) := rfl
  unfold checkFrameInclusion frameReservations
  rw [checkFrameTransaction_replaceUncommittedData fork chainId hshape]
  simp only [hexec, hstate, hfees, hnonce, hblobs]

/-- Replacing uncommitted proof witness bytes preserves admission, claims, and introspection. -/
theorem checkFrameInclusion_and_introspection_of_uncommittedWitnessReplacement
    {fork : Fork} (chainId : UInt64) (block : BlockEnvironment fork) (used : BlockGas)
    (state : EthLib.Execution.State.TransactionState) (env : FrameTxEnv)
    (newData : Frame → ByteArray)
    (hshape : ∀ f ∈ env.tx.frames, f.mode = .proof →
      (newData f).size = f.data.size ∧
        (newData f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    let frames := env.tx.frames.map fun f =>
      if f.mode = .proof then { f with data := newData f } else f
    let tx2 := { env.tx with frames }
    let env2 := { env with tx := tx2 }
    checkFrameTransaction fork chainId tx2 = checkFrameTransaction fork chainId env.tx ∧
      checkFrameInclusion chainId block used state tx2 =
        checkFrameInclusion chainId block used state env.tx ∧
      (∀ verifier key msg, env2.hasClaim verifier key msg = env.hasClaim verifier key msg) ∧
      ∀ index receipts st pool other param,
        let view : FrameView := ⟨env, index, receipts⟩
        let view2 : FrameView := ⟨env2, index, receipts⟩
        FrameTxEnv.txParam fork view2 pool param = FrameTxEnv.txParam fork view pool param ∧
          FrameTxEnv.frameParam view2 st other param = FrameTxEnv.frameParam view st other param ∧
          FrameTxEnv.frameData view2 other = FrameTxEnv.frameData view other := by
  refine ⟨checkFrameTransaction_replaceUncommittedData fork chainId hshape,
    checkFrameInclusion_replaceUncommittedData chainId block used state hshape,
    replaceUncommittedData_hasClaim env newData hshape, ?_⟩
  · intro index receipts st pool other param
    refine ⟨?_, replaceUncommittedData_frameParam ⟨env, index, receipts⟩ newData hshape st other
        param,
      replaceUncommittedData_frameData ⟨env, index, receipts⟩ newData other⟩
    simp only [FrameTxEnv.txParam, List.length_map]

end EthLib.Execution.Transactions
