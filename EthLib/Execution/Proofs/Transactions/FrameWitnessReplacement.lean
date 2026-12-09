module

public import EthLib.Execution.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameGas

/-!
# Proofs: replacing the witness of a proof frame

Replacing a proof tail with one of the same length preserves [EIP-8141][eip-8141] admission.

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#signature-hash
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State (TransactionState)

private def replaceProofData (data : Frame → ByteArray) (f : Frame) : Frame :=
  if f.mode = .proof then { f with data := data f } else f

private theorem replaceProofData_fields (data : Frame → ByteArray) (f : Frame) :
    (replaceProofData data f).mode = f.mode ∧
      (replaceProofData data f).flags = f.flags ∧
      (replaceProofData data f).target = f.target ∧
      (replaceProofData data f).limits = f.limits ∧
      (replaceProofData data f).value = f.value := by
  unfold replaceProofData
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem replaceProofData_shape {data : Frame → ByteArray} {f : Frame}
    (h : f.mode = .proof → (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    (replaceProofData data f).data.size = f.data.size ∧
      (replaceProofData data f).data.extract 0 PROOF_CLAIM_LENGTH =
        f.data.extract 0 PROOF_CLAIM_LENGTH := by
  unfold replaceProofData
  split
  · rename_i hproof
    exact h hproof
  · exact ⟨rfl, rfl⟩

/-- Replacing the data of a proof frame with the same claim and length preserves its elided item. -/
theorem elidedFrameItem_eq_of_proofData {f : Frame} {data : ByteArray}
    (hmode : f.mode = .proof) (hsize : data.size = f.data.size)
    (hclaim : data.extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    elidedFrameItem { f with data } = elidedFrameItem f := by
  simp only [elidedFrameItem, hmode, ite_true, ByteArray.size_extract, Nat.min_self, hsize, hclaim]
  simp only [Frame.itemWith, hmode]

private theorem map_replaceProofData {α : Type} {data : Frame → ByteArray}
    {frames : List Frame} {read : Frame → α}
    (h : ∀ f ∈ frames, read (replaceProofData data f) = read f) :
    (frames.map (replaceProofData data)).map read = frames.map read := by
  rw [List.map_map]
  exact List.map_congr_left h

private theorem frameSignatureHash_replaceProofData {tx : FrameTransaction}
    {data : Frame → ByteArray}
    (h : ∀ f ∈ tx.frames, f.mode = .proof → (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    frameSignatureHash { tx with frames := tx.frames.map (replaceProofData data) } =
      frameSignatureHash tx := by
  have hframes := map_replaceProofData (read := elidedFrameItem) (fun f hf => by
    by_cases hmode : f.mode = .proof
    · rw [show replaceProofData data f = { f with data := data f } by
        simp only [replaceProofData, hmode, ite_true]]
      exact elidedFrameItem_eq_of_proofData hmode (h f hf hmode).1 (h f hf hmode).2
    · simp only [replaceProofData, hmode, ite_false])
  unfold frameSignatureHash FrameTransaction.itemWith
  rw [hframes]

private theorem frameIntrinsicGas_replaceProofData (fork : Fork) {tx : FrameTransaction}
    {data : Frame → ByteArray}
    (h : ∀ f ∈ tx.frames, f.mode = .proof → (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    frameIntrinsicGas fork { tx with frames := tx.frames.map (replaceProofData data) } =
      frameIntrinsicGas fork tx := by
  have hsize := map_replaceProofData (read := fun f => f.data.size)
    (fun f hf => (replaceProofData_shape (h f hf)).1)
  have htokens := map_replaceProofData (data := data) (frames := tx.frames)
    (read := frameDataTokens) (fun f hf => by
    unfold replaceProofData
    split
    · rename_i hmode
      obtain ⟨hsize, hclaim⟩ := h f hf hmode
      exact frameDataTokens_eq_of_proof hmode hmode hsize hclaim
    · rfl)
  have htransfers : ((tx.frames.map (replaceProofData data)).filter (paysTransfer tx)).length =
      (tx.frames.filter (paysTransfer tx)).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
    apply List.countP_congr
    intro f _
    obtain ⟨_, _, htarget, _, hvalue⟩ := replaceProofData_fields data f
    simp only [Function.comp_apply, paysTransfer, htarget, hvalue]
  unfold frameIntrinsicGas frameBaseGas
  change (do
    let nonce ← nonceCalldata fork tx
    pure _) = (do
    let nonce ← nonceCalldata fork tx
    pure _)
  have hpay : paysTransfer { tx with frames := tx.frames.map (replaceProofData data) } =
      paysTransfer tx := rfl
  simp only [List.length_map, hsize, htokens, hpay, htransfers]

private theorem claimWord_eq_of_extract_eq {a b : ByteArray}
    (hclaim : a.extract 0 PROOF_CLAIM_LENGTH = b.extract 0 PROOF_CLAIM_LENGTH)
    {offset : Nat} (hoffset : offset + 32 ≤ PROOF_CLAIM_LENGTH) :
    claimWord a offset = claimWord b offset := by
  have h := congrArg (fun bytes : ByteArray => bytes.extract offset (offset + 32)) hclaim
  rw [ByteArray.extract_extract, ByteArray.extract_extract] at h
  simp only [Nat.zero_add, Nat.min_eq_left hoffset] at h
  simp only [claimWord, h]

private theorem map_getElem?_replaceProofData {α : Type} (data : Frame → ByteArray)
    (frames : List Frame) (read : Frame → α)
    (hread : ∀ f ∈ frames, read (replaceProofData data f) = read f) (i : Nat) :
    ((frames.map (replaceProofData data))[i]?).map read = frames[i]?.map read := by
  rw [← List.getElem?_map, ← List.getElem?_map, map_replaceProofData hread]

private theorem inAtomicBatch_replaceProofData (data : Frame → ByteArray) (frames : List Frame)
    (i : Nat) : inAtomicBatch (frames.map (replaceProofData data)) i = inAtomicBatch frames i := by
  have hflag (j : Nat) : ((frames.map (replaceProofData data))[j]?).any
      (·.flags.atomicBatch) = frames[j]?.any (·.flags.atomicBatch) := by
    rw [List.getElem?_map]
    cases frames[j]? with
    | none => rfl
    | some f => exact congrArg FrameFlags.atomicBatch (replaceProofData_fields data f).2.1
  simp only [inAtomicBatch, hflag]

private theorem validateFrame_replaceProofData {tx : FrameTransaction} {data : Frame → ByteArray}
    {f : Frame}
    (h : f.mode = .proof → (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH)
    (i : Nat) (seenAssert seenExpiry : Bool) :
    validateFrame { tx with frames := tx.frames.map (replaceProofData data) } i
        (replaceProofData data f) seenAssert seenExpiry =
      validateFrame tx i f seenAssert seenExpiry := by
  obtain ⟨hm, hf, ht, hl, hv⟩ := replaceProofData_fields data f
  obtain ⟨hs, hp⟩ := replaceProofData_shape h
  have hk := claimWord_eq_of_extract_eq hp (offset := 0) (by decide)
  have hmode := map_getElem?_replaceProofData data tx.frames Frame.mode
    (fun f _ => (replaceProofData_fields data f).1)
  -- The proof prefix rule looks at the previous mode, and the batch rule looks at the next.
  unfold validateFrame
  simp only [ensure, hm, hf, ht, hl, hv, hs, hk, hmode, inAtomicBatch_replaceProofData]
  rw [List.getElem?_map]
  cases tx.frames[i + 1]? with
  | none => rfl
  | some next => simp only [Option.map_some, (replaceProofData_fields data next).1]

private theorem validateFrames_replaceProofData {tx : FrameTransaction} {data : Frame → ByteArray}
    {frames : List Frame}
    (h : ∀ f ∈ frames, f.mode = .proof → (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH)
    (i total : Nat) (seenAssert seenExpiry : Bool) :
    validateFrames { tx with frames := tx.frames.map (replaceProofData data) }
        (frames.map (replaceProofData data)) i total seenAssert seenExpiry =
      validateFrames tx frames i total seenAssert seenExpiry := by
  induction frames generalizing i total seenAssert seenExpiry with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons, validateFrames, ensure, (replaceProofData_fields data f).2.2.2.1,
      validateFrame_replaceProofData (h f (List.mem_cons_self ..)),
      ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]

private theorem limits_replaceProofData (tx : FrameTransaction) (data : Frame → ByteArray) :
    let replaced := { tx with frames := tx.frames.map (replaceProofData data) }
    executionLimits replaced = executionLimits tx ∧ stateLimits replaced = stateLimits tx := by
  have hExecution := map_replaceProofData (data := data) (frames := tx.frames)
    (read := fun f => f.limits.execution.toNat)
    (fun f _ => congrArg (fun limits => limits.execution.toNat)
      (replaceProofData_fields data f).2.2.2.1)
  have hState := map_replaceProofData (data := data) (frames := tx.frames)
    (read := fun f => f.limits.state.toNat)
    (fun f _ => congrArg (fun limits => limits.state.toNat)
      (replaceProofData_fields data f).2.2.2.1)
  exact ⟨congrArg List.sum hExecution, congrArg List.sum hState⟩

private theorem validateFrameTransaction_replaceProofData (fork : Fork) {tx : FrameTransaction}
    {data : Frame → ByteArray}
    (h : ∀ f ∈ tx.frames, f.mode = .proof → (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    validateFrameTransaction fork { tx with frames := tx.frames.map (replaceProofData data) } =
      validateFrameTransaction fork tx := by
  obtain ⟨hExecution, hState⟩ := limits_replaceProofData tx data
  -- The transaction form depends on whether an assertion frame occurs.
  have hForm :
      ({ tx with frames := tx.frames.map (replaceProofData data) } : FrameTransaction).fork =
        tx.fork := by
    have hAssertions := map_replaceProofData (data := data) (frames := tx.frames)
      (read := fun f => f.mode == .assert)
      (fun f _ => congrArg (· == .assert) (replaceProofData_fields data f).1)
    have hAny := congrArg (fun flags : List Bool => flags.any id) hAssertions
    simp only [List.any_map, Function.id_comp] at hAny
    dsimp only [FrameTransaction.fork]
    rw [List.any_map, hAny]
  unfold validateFrameTransaction
  simp only [ensure, hForm, List.length_map, validateFrames_replaceProofData h,
    frameSignatureHash_replaceProofData h, frameIntrinsicGas_replaceProofData fork h,
    hExecution, hState]

private theorem checkFrameTransaction_replaceProofData (fork : Fork) (chainId : UInt64)
    {tx : FrameTransaction} {data : Frame → ByteArray}
    (h : ∀ f ∈ tx.frames, f.mode = .proof → (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    checkFrameTransaction fork chainId { tx with frames := tx.frames.map (replaceProofData data) } =
      checkFrameTransaction fork chainId tx := by
  unfold checkFrameTransaction
  rw [validateFrameTransaction_replaceProofData fork h]

/-- Replacing proof data at the same claim and length preserves the full block inclusion result.

Inclusion returns the same error or the same validation, fees, nonce and state with its reads. -/
theorem checkFrameInclusion_eq_of_proofData {fork : Fork}
    (chainId : UInt64) (env : BlockEnvironment fork) (used : BlockGas) (state : TransactionState)
    {tx : FrameTransaction} {data : Frame → ByteArray}
    (h : ∀ f ∈ tx.frames, f.mode = .proof → (data f).size = f.data.size ∧
      (data f).extract 0 PROOF_CLAIM_LENGTH = f.data.extract 0 PROOF_CLAIM_LENGTH) :
    let frames := tx.frames.map fun f => if f.mode = .proof then { f with data := data f } else f
    checkFrameInclusion chainId env used state { tx with frames } =
      checkFrameInclusion chainId env used state tx := by
  let tx' := { tx with frames := tx.frames.map (replaceProofData data) }
  change checkFrameInclusion chainId env used state tx' =
    checkFrameInclusion chainId env used state tx
  obtain ⟨hExecution, hState⟩ := limits_replaceProofData tx data
  change executionLimits tx' = executionLimits tx at hExecution
  change stateLimits tx' = stateLimits tx at hState
  have hfees : frameFees tx' = frameFees tx := rfl
  have hsender : tx'.sender = tx.sender := rfl
  have hnonce (s : TransactionState) : checkNonceSet s tx' = checkNonceSet s tx := rfl
  have hblobs : EthLib.Execution.Fees.BlobBaseFee.calculateTotalBlobGas (.frame tx') =
      EthLib.Execution.Fees.BlobBaseFee.calculateTotalBlobGas (.frame tx) := rfl
  have hcheck : checkFrameTransaction fork chainId tx' = checkFrameTransaction fork chainId tx :=
    checkFrameTransaction_replaceProofData fork chainId h
  unfold checkFrameInclusion frameReservations
  simp only [hcheck, hExecution, hState, hfees, hnonce, hblobs, hsender]

end EthLib.Execution.Transactions
