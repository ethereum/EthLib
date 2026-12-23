module

public import EthLib.Base.Proofs.Forall2
public import EthLib.Execution.Evm.FrameContext
public import EthLib.Execution.Transactions.FrameInclusion
import EthLib.Base.Proofs.Bytes
import EthLib.Execution.Proofs.FrameTransactions.Claims
import EthLib.Execution.Proofs.Transactions.Envelope
import EthLib.Execution.Proofs.Transactions.FrameGas

/-!
# Proofs: replacing the proof bytes of a frame transaction

The signature hash covers the claim of a proof frame and the length of its proof, not the proof.

So new proof bytes of the same length keep the static checks and the block inclusion result.

They also keep every claim query, `HASCLAIM` among them.

They keep `TXPARAM`, `FRAMEPARAM` and the data that frames can read.

The transaction hash stays the same too.

The payload hash and proof verification still read the proof bytes.

Source: [EIP-8141, Unsigned proof bytes][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#unsigned-proof-bytes
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions

/-- The frame with new data if it is a proof frame, else the frame unchanged. -/
def replaceProofData (data : Frame → ByteArray) (f : Frame) : Frame :=
  if f.mode = .proof then { f with data := data f } else f

/-- The new data of each proof frame has its length and starts with its claim. -/
def ProofDataKeepsClaim (data : Frame → ByteArray) (frames : List Frame) : Prop :=
  ∀ f ∈ frames, f.mode = .proof →
    (data f).size = f.data.size ∧ (data f).extract 0 (claimLength f.data) = f.claim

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
      (data f).size = f.data.size ∧ (data f).extract 0 (claimLength f.data) = f.claim) :
    (replaceProofData data f).data.size = f.data.size ∧
      (replaceProofData data f).data.extract 0 (claimLength f.data) = f.claim := by
  unfold replaceProofData
  split
  · rename_i h
    exact hshape h
  · exact ⟨rfl, rfl⟩

/-- New data of the same length that starts with the claim of a proof frame keeps its elided item.
-/
theorem elidedFrameItem_eq_of_proofData (index : Nat) {f : Frame} {data : ByteArray}
    (hmode : f.mode = .proof) (hsize : data.size = f.data.size)
    (hclaim : data.extract 0 (claimLength f.data) = f.claim) :
    elidedFrameItem index { f with data } = elidedFrameItem index f := by
  have hc := claimLength_eq_of_extract hclaim
  obtain ⟨hk, hm⟩ := claimLengths_eq_of_extract hclaim
  have hz := claimKeyNonzero_eq_of_extract hclaim
  have hflags := frameFlags_and_elided f.flags
  simp only [elidedFrameItem, hmode, ↓reduceIte, elideProofData, hc, hsize, hclaim, Frame.claim,
    Frame.itemWith, hflags, ne_eq, not_true_eq_false, validateProofClaim, hk, hm, hz]

/-- One frame stays unchanged or gets new proof bytes of the same size with the same claim. -/
def ProofReplacement (f g : Frame) : Prop :=
  f = g ∨ f.mode = .proof ∧ ∃ data : ByteArray, g = { f with data } ∧
    data.size = f.data.size ∧ data.extract 0 (claimLength f.data) = f.claim

private theorem signingItems_eq {frames others : List Frame}
    (changes : List.Forall₂ ProofReplacement frames others) (start : Nat) :
    (frames.zipIdx start).mapM (fun (f, i) => elidedFrameItem i f) =
      (others.zipIdx start).mapM (fun (f, i) => elidedFrameItem i f) := by
  induction changes generalizing start with
  | nil => rfl
  | @cons f g fs gs h _ ih =>
    have head : elidedFrameItem start f = elidedFrameItem start g := by
      rcases h with rfl | ⟨hp, d, rfl, hs, hc⟩
      · rfl
      · exact (elidedFrameItem_eq_of_proofData start hp hs hc).symm
    simp only [List.zipIdx_cons, List.mapM_cons, head, ih]

/-- A separate replacement at each position preserves the signature hash, even for equal frames. -/
theorem frameSignatureHash40_of_proofReplacements {tx : FrameTransaction} {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement tx.frames frames) :
    frameSignatureHash40 { tx with frames } = frameSignatureHash40 tx := by
  unfold frameSignatureHash40 frameSigningItem FrameTransaction.itemWithFrames
  rw [signingItems_eq changes 0]

/-- A separate replacement at each position preserves the transaction identifier. -/
theorem frameTransactionHash_of_proofReplacements {tx : FrameTransaction} {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement tx.frames frames) :
    frameTransactionHash { tx with frames } = frameTransactionHash tx := by
  unfold frameTransactionHash frameSignatureHash
  rw [frameSignatureHash40_of_proofReplacements changes]

private theorem proofReplacements_map {frames : List Frame} {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data frames) :
    List.Forall₂ ProofReplacement frames (frames.map (replaceProofData data)) := by
  induction frames with
  | nil => exact .nil
  | cons f fs ih =>
    rw [List.map_cons]
    refine .cons ?_ (ih fun g hg => hshape g (List.mem_cons_of_mem f hg))
    unfold replaceProofData
    split
    · rename_i hp
      exact .inr ⟨hp, data f, rfl, hshape f List.mem_cons_self hp⟩
    · exact .inl rfl

private theorem map_replaceProofData_congr {α : Type} {data : Frame → ByteArray}
    {frames : List Frame} {read : Frame → α}
    (h : ∀ f ∈ frames, read (replaceProofData data f) = read f) :
    (frames.map (replaceProofData data)).map read = frames.map read := by
  rw [List.map_map]
  exact List.map_congr_left h

/-- New proof bytes of the same length and claim keep the 40-byte signature hash. -/
theorem frameSignatureHash40_replaceProofData {tx : FrameTransaction} {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data tx.frames) :
    frameSignatureHash40 { tx with frames := tx.frames.map (replaceProofData data) } =
      frameSignatureHash40 tx := by
  exact frameSignatureHash40_of_proofReplacements (proofReplacements_map hshape)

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
      exact frameDataTokens_eq_of_proof h h hsize (Frame.claim_withData hprefix)
    · rfl)
  -- The target and mode stay the same, as does the proof length after the claim.
  have hproof := map_replaceProofData_congr (data := data) (frames := tx.frames)
    (read := proofFloorBytes fork) (fun f hf => by
    unfold replaceProofData
    split
    · rename_i h
      obtain ⟨hsize, hprefix⟩ := hshape f hf h
      simp only [proofFloorBytes, Frame.proof_size, hsize, claimLength_eq_of_extract hprefix]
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
      · have hclaim : 2 ≤ claimLength f.data := by
          unfold claimLength
          omega
        -- A slice up to past the end is the whole array.
        have whole : ∀ b : ByteArray, b.size ≤ claimLength f.data →
            b.extract 0 (claimLength f.data) = b := fun b fits => by
          rw [← Nat.max_eq_left fits]
          exact ByteArray.extract_zero_max_size
        unfold Frame.claim at hprefix
        rw [whole (data f) (by omega), whole f.data (by omega)] at hprefix
        rw [hprefix]
      · simp [Serialization.Rlp.isSingleLowByte, hsize, hone]
    · rfl
  have hpay : paysTransfer { tx with frames := tx.frames.map (replaceProofData data) } =
      paysTransfer tx := rfl
  unfold frameIntrinsicGas frameBaseGas
  simp only [List.length_map, htokens, hpay, htransferLen, hcontent, hproof]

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
      (data f).size = f.data.size ∧ (data f).extract 0 (claimLength f.data) = f.claim)
    (i : Nat) (seenExpiry : Bool) :
    validateFrame { tx with frames := tx.frames.map (replaceProofData data) } i
        (replaceProofData data f) seenExpiry =
      validateFrame tx i f seenExpiry := by
  obtain ⟨hm, hf, ht, hl, hv⟩ := replaceProofData_fields data f
  obtain ⟨hs, hp⟩ := replaceProofData_shape hshape
  -- The new data starts with the claim, so the rules read the same claim from it.
  obtain ⟨hk, hmsg⟩ := claimLengths_eq_of_extract hp
  have hlen := claimLength_eq_of_extract hp
  have hz := claimKeyNonzero_eq_of_extract hp
  have hmode := replaceProofData_at data tx.frames Frame.mode
    (fun f _ => (replaceProofData_fields data f).1)
  -- The proof prefix rule reads the mode of the previous frame, the batch rule that of the next.
  unfold validateFrame
  simp only [validateProofClaim, ensure, hm, hf, ht, hl, hv, hs, hk, hmsg, hlen, hz, hmode,
    replaceProofData_batch]
  rw [List.getElem?_map]
  cases hnext : tx.frames[i + 1]? with
  | none => rfl
  | some next => simp only [Option.map_some, (replaceProofData_fields data next).1]

private theorem validateFrames_replaceProofData {tx : FrameTransaction}
    {data : Frame → ByteArray} {frames : List Frame} (hshape : ProofDataKeepsClaim data frames)
    (i : Nat) (seenExpiry : Bool) :
    validateFrames { tx with frames := tx.frames.map (replaceProofData data) }
        (frames.map (replaceProofData data)) i seenExpiry =
      validateFrames tx frames i seenExpiry := by
  induction frames generalizing i seenExpiry with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons, validateFrames,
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
  unfold validateFrameTransaction
  simp only [ensure, List.length_map, validateFrames_replaceProofData hshape,
    frameSignatureHash40_replaceProofData hshape,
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
      checkFrameNonce s { tx with frames := tx.frames.map (replaceProofData data) } =
        checkFrameNonce s tx := rfl
  have hblobs : EthLib.Execution.Transactions.calculateTotalBlobGas
      (.frame { tx with frames := tx.frames.map (replaceProofData data) }) =
      EthLib.Execution.Transactions.calculateTotalBlobGas (.frame tx) := rfl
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

/-- New proof bytes of the same length and claim keep every answer of a query on claims.

So they keep every answer of `HASCLAIM`. -/
theorem provesClaim_replaceProofData (env : FrameTxEnv) {data : Frame → ByteArray}
    (hshape : ProofDataKeepsClaim data env.tx.frames) (verifier : U256) (claim : ByteArray) :
    FrameTxEnv.provesClaim
        { env with tx := { env.tx with frames := env.tx.frames.map (replaceProofData data) } }
        verifier claim =
      env.provesClaim verifier claim := by
  let test := fun f : Frame =>
    decide (f.mode = .proof) && decide ((env.tx.resolveTarget f).toU256 = verifier) &&
      env.resolvedClaim f.data == claim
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
  have htest : test (replaceProofData data f) = test f := by
    simp only [test, hm, FrameTransaction.resolveTarget, ht, FrameTxEnv.resolvedClaim,
      resolveClaim_eq_of_extract hp]
    rfl
  rw [Function.comp_apply, htest]

/-- New data in proof frames keeps every answer of `TXPARAM`.

`TXPARAM` reads the number of frames, never the data of a frame. -/
theorem txParam_replaceProofData (view : FrameView) (data : Frame → ByteArray)
    (pool : Nat) (param : U256) :
    FrameTxEnv.txParam
        { view with env := { view.env with
          tx := { view.env.tx with frames := view.env.tx.frames.map (replaceProofData data) } } }
        pool param =
      FrameTxEnv.txParam view pool param := by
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

/-! ## Independent replacements at each position -/

/-- A replacement preserves the resolved claim, including substitution of the signature hash. -/
theorem ProofReplacement.resolvedClaim {f g : Frame} (change : ProofReplacement f g)
    (env : FrameTxEnv) : env.resolvedClaim g.data = env.resolvedClaim f.data := by
  rcases change with rfl | ⟨_, _, rfl, _, hc⟩
  · rfl
  · exact resolveClaim_eq_of_extract hc _

/-- A read that no single replacement function changes also ignores a replacement per position. -/
private theorem eq_of_proofReplacements {α : Type} {frames others : List Frame}
    (changes : List.Forall₂ ProofReplacement frames others) (read : List Frame → α)
    (keeps : ∀ fs data, ProofDataKeepsClaim data fs →
      read (fs.map (replaceProofData data)) = read fs) :
    read others = read frames := by
  -- Both lists become the same list when we fill each proof with zeros.
  let zero := fun f : Frame => f.claim ++ ByteArray.mk (Array.replicate f.proof.size 0)
  have shape (fs) : ProofDataKeepsClaim zero fs := by
    intro f _ _
    have size : (zero f).size = f.data.size := by
      simpa [zero] using f.claim_size_add_proof_size
    refine ⟨size, ?_⟩
    -- The claim can be shorter than its declared length before validation.
    rw [← ByteArray.extract_zero_size (b := zero f), ByteArray.extract_extract,
      Nat.zero_add, Nat.zero_add, size]
    exact ByteArray.extract_append_eq_left (by simp [Frame.claim])
  have same : others.map (replaceProofData zero) = frames.map (replaceProofData zero) := by
    induction changes with
    | nil => rfl
    | @cons f g fs gs h _ ih =>
      rw [List.map_cons, List.map_cons, ih]
      rcases h with rfl | ⟨hp, d, rfl, hs, hc⟩
      · rfl
      · simp only [replaceProofData, hp, ↓reduceIte, zero, Frame.claim, hc,
          Frame.proof_size, hs, claimLength_eq_of_extract hc]
  rw [← keeps others zero (shape others), same, keeps frames zero (shape frames)]

/-- Replacing proofs independently preserves all static checks. -/
theorem checkFrameTransaction_of_proofReplacements (fork : Fork) (chainId : UInt64)
    {tx : FrameTransaction} {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement tx.frames frames) :
    checkFrameTransaction fork chainId { tx with frames } =
      checkFrameTransaction fork chainId tx :=
  eq_of_proofReplacements changes (fun fs => checkFrameTransaction fork chainId
    { tx with frames := fs }) fun fs _ h =>
      checkFrameTransaction_replaceProofData fork chainId (tx := { tx with frames := fs }) h

/-- Replacing proofs independently preserves the inclusion result, including fees and state. -/
theorem checkFrameInclusion_of_proofReplacements {fork : Fork} (chainId : UInt64)
    (block : BlockEnvironment fork) (used : BlockGas)
    (state : EthLib.Execution.State.TransactionState) {tx : FrameTransaction} {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement tx.frames frames) :
    checkFrameInclusion chainId block used state { tx with frames } =
      checkFrameInclusion chainId block used state tx :=
  eq_of_proofReplacements changes (fun fs => checkFrameInclusion chainId block used state
    { tx with frames := fs }) fun fs _ h =>
      checkFrameInclusion_replaceProofData chainId block used state
        (tx := { tx with frames := fs }) h

/-- Replacing proofs independently preserves every answer to a claim query. -/
theorem provesClaim_of_proofReplacements (env : FrameTxEnv) {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames) (verifier : U256)
    (claim : ByteArray) :
    FrameTxEnv.provesClaim { env with tx := { env.tx with frames } } verifier claim =
      env.provesClaim verifier claim :=
  eq_of_proofReplacements changes (fun fs => FrameTxEnv.provesClaim
    { env with tx := { env.tx with frames := fs } } verifier claim) fun fs _ h =>
      provesClaim_replaceProofData { env with tx := { env.tx with frames := fs } } h verifier claim

/-- Replacing proofs independently preserves every answer of `TXPARAM`. -/
theorem txParam_of_proofReplacements (view : FrameView) {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement view.env.tx.frames frames) (pool : Nat)
    (param : U256) :
    FrameTxEnv.txParam
        { view with env := { view.env with tx := { view.env.tx with frames } } } pool param =
      FrameTxEnv.txParam view pool param := by
  simp only [FrameTxEnv.txParam, changes.length_eq]

/-- Replacing proofs independently preserves every answer of `FRAMEPARAM`. -/
theorem frameParam_of_proofReplacements (view : FrameView) {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement view.env.tx.frames frames) (st : FrameTxState)
    (index param : U256) :
    FrameTxEnv.frameParam
        { view with env := { view.env with tx := { view.env.tx with frames } } } st index param =
      FrameTxEnv.frameParam view st index param :=
  eq_of_proofReplacements changes (fun fs => FrameTxEnv.frameParam
    { view with env := { view.env with tx := { view.env.tx with frames := fs } } }
    st index param) fun fs _ h =>
      frameParam_replaceProofData
        { view with env := { view.env with tx := { view.env.tx with frames := fs } } }
        h st index param

/-- Replacing proofs independently preserves all data that frames can read. -/
theorem frameData_of_proofReplacements (view : FrameView) {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement view.env.tx.frames frames) (index : U256) :
    FrameTxEnv.frameData
        { view with env := { view.env with tx := { view.env.tx with frames } } } index =
      FrameTxEnv.frameData view index :=
  eq_of_proofReplacements changes (fun fs => FrameTxEnv.frameData
    { view with env := { view.env with tx := { view.env.tx with frames := fs } } }
    index) fun fs data _ =>
      frameData_replaceProofData
        { view with env := { view.env with tx := { view.env.tx with frames := fs } } }
        data index

end EthLib.Execution.Transactions
