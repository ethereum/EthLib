module

public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Rpc.Errors
public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Execution.Proofs.Transactions.Network
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: the submission of a raw transaction

From Dencun, a blob transaction is read only in its network form.

The hash that a submission returns is the hash of the transaction that its raw form holds.

A network form is accepted only when its blobs pass their checks, KZG proofs included.

The next block in which a transaction is checked has the next base fee of the fee history.

A frame transaction must pass inclusion and its run at the sender's current nonce.

Other transactions may have a future nonce, which never fails the checks of the nonce.

The code of a failed check is in a group that the method lists.

It lies in the range of that group.

Two failed checks get the same code only when they are of the same kind.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- A frame transaction in the form of a block has no list after its type.

Its payload starts with the chain ID, so a network form is never read in its place. -/
theorem startsWithList_of_decodeTransaction_frame {fork : Fork} {bytes : ByteArray}
    {f : FrameTransactions.FrameTransaction} (h : decodeTransaction fork bytes = .ok (.frame f)) :
    Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = false := by
  obtain ⟨he, -⟩ := encodeTransaction_of_decodeTransaction h
  simp only [encodeTransaction, map_ok_iff] at he
  obtain ⟨payload, hp, rfl⟩ := he
  have hx : ((typedBytes .frame payload).data.toList.drop 1).toArray =
      payload.data := by
    simp [typedBytes]
  unfold Network.startsWithList
  rw [hx, show (⟨payload.data⟩ : ByteArray) = payload from rfl,
    Serialization.Rlp.decode_encode _ _ hp]
  -- The chain ID comes first, and it is a byte string.
  rfl

/-- A network form of a frame transaction is a list after its type, whose first item is a list. -/
theorem startsWithList_of_decodeNetwork {fork : Fork} {bytes : ByteArray}
    {w : NetworkBlobTransaction} {f : FrameTransactions.FrameTransaction}
    (h : decodeNetwork fork bytes = .ok w) (hw : w.tx = .frame f) :
    Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true := by
  obtain ⟨rest, hd⟩ := tx_of_decodeNetwork h
  unfold Network.startsWithList
  rw [hd, hw]
  -- The payload body of a frame transaction is a list.
  rfl

/-- A transaction decoded in the form of a block with the first byte 6 is a frame transaction. -/
theorem isFrame_of_decodeTransaction {fork : Fork} {bytes : ByteArray} {tx : Transaction}
    (h : decodeTransaction fork bytes = .ok tx)
    (h6 : bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE) : tx.isFrame = true := by
  obtain ⟨h0, hLegacy, hTyped⟩ :=
    encodeTransaction_head (encodeTransaction_of_decodeTransaction h).1
  have hget : bytes.data[0]? = some bytes[0] := Array.getElem?_eq_getElem (by simpa using h0)
  rw [hget, Option.some.injEq] at h6
  -- A legacy transaction starts with a byte of at least `0xc0`, so it is not 6.
  have hne : tx.type ≠ .legacy := fun hz => by
    have := hLegacy.mp hz
    rw [h6] at this
    exact absurd this (by decide)
  have ht := hTyped hne
  rw [h6] at ht
  cases tx <;>
    simp_all [Transaction.type, Transaction.isFrame, TxType.toByte,
      FrameTransactions.FRAME_TX_TYPE]

/-- The raw form decodes to a network form exactly when the decoder of that form reads it.

It decodes to a plain form exactly when the decoder of a block reads a transaction from it.

That transaction is not a blob transaction, and it carries no blobs.
-/
theorem decodeRawTransaction_eq_ok_iff (fork : Fork) (bytes : ByteArray) (raw : RawTransaction) :
    decodeRawTransaction fork bytes = .ok raw ↔
      match raw with
      | .plain tx => decodeTransaction fork bytes = .ok tx ∧ tx.type ≠ .blob ∧ tx.blobHashes = []
      | .network w => decodeNetwork fork bytes = .ok w := by
  -- A decoded transaction is a blob transaction exactly when its first byte is 3.
  have head {tx : Transaction} (h : decodeTransaction fork bytes = .ok tx) :
      tx.type = .blob ↔ bytes.data[0]? = some 3 :=
    type_eq_blob_iff_of_encodeTransaction (encodeTransaction_of_decodeTransaction h).1
  -- Bytes that decode to a network form meet one of the two guards of the network form.
  have net {w : NetworkBlobTransaction} (h : decodeNetwork fork bytes = .ok w) :
      (bytes.data[0]? = some 3 ∧ .dencun ≤ fork) ∨
        (bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
          Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true) := by
    have h0 := getElem?_zero_of_decodeNetwork h
    have hf := hasNetworkForm_of_decodeNetwork h
    rw [hasNetworkForm_iff] at hf
    rcases hf with ⟨h3, hd3⟩ | ⟨h6, hd6⟩
    · exact .inl ⟨h0.trans (by rw [h3]), hd3⟩
    · refine .inr ⟨h0.trans (by rw [h6]), hd6, ?_⟩
      cases hw : w.tx with
      | blob tx => simp [hw, BlobCarrier.type, FrameTransactions.FRAME_TX_TYPE] at h6
      | frame tx => exact startsWithList_of_decodeNetwork h hw
  -- A decoded transaction never meets the guard of a frame transaction's network form.
  have notFrameNet {tx : Transaction} (h : decodeTransaction fork bytes = .ok tx) :
      ¬(bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
          Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true) := by
    rintro ⟨h6, -, hs⟩
    have hframe := isFrame_of_decodeTransaction h h6
    cases tx with
    | frame f => rw [startsWithList_of_decodeTransaction_frame h] at hs; cases hs
    | _ => cases hframe
  -- No network form decodes past both guards.
  have noNet (hc : ¬(bytes.data[0]? = some 3 ∧ .dencun ≤ fork))
      (hf : ¬(bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
        Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true))
      (w : NetworkBlobTransaction) :
      decodeNetwork fork bytes ≠ .ok w := fun h => (net h).elim hc hf
  unfold decodeRawTransaction
  by_cases hc : bytes.data[0]? = some 3 ∧ .dencun ≤ fork
  · -- Under the guard, a decoded block transaction starts with 3, so it is a blob transaction.
    rw [ite_eq_left hc]
    cases raw with
    | plain tx =>
      simp only [map_ok_iff, reduceCtorEq, and_false, exists_false, false_iff, not_and]
      exact fun h h3 => absurd ((head h).mpr hc.1) h3
    | network w =>
      simp only [map_ok_iff, RawTransaction.network.injEq, exists_eq_right]
  rw [ite_eq_right hc]
  by_cases hf : bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
      Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true
  · rw [ite_eq_left hf]
    cases raw with
    | plain tx =>
      simp only [map_ok_iff, reduceCtorEq, and_false, exists_false, false_iff, not_and]
      exact fun h => absurd hf (notFrameNet h)
    | network w =>
      simp only [map_ok_iff, RawTransaction.network.injEq, exists_eq_right]
  rw [ite_eq_right hf]
  have hn := noNet hc hf
  rcases hd : decodeTransaction fork bytes with e | tx
  · cases raw <;> simp [Except.mapError, bind, Except.bind, hn]
  ·
    have hType : tx.type ≠ .blob := fun h3 => hc ⟨(head hd).mp h3, by
      -- A blob transaction decodes only from Dencun, so the guard would have held.
      have hFork := (encodeTransaction_of_decodeTransaction hd).2
      have : tx.typeAddedAt = .dencun := by
        cases tx <;> first | rfl | simp [Transaction.type] at h3
      exact this ▸ hFork⟩
    cases raw with
    | network w =>
      simp only [hn, iff_false]
      cases tx <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw]
      split <;> simp
    | plain t =>
      simp only [Except.ok.injEq]
      cases tx with
      | blob b => exact absurd rfl hType
      | frame f =>
        by_cases hb : f.blobVersionedHashes = []
        · simp [Except.mapError, bind, Except.bind, hb, pure, Except.pure, Transaction.blobHashes,
            Transaction.type]
          rintro rfl
          simp [hb]
        · have hb' : f.blobVersionedHashes.isEmpty = false := by
            simpa [List.isEmpty_iff] using hb
          simp [Except.mapError, bind, Except.bind, hb', throw, throwThe, MonadExceptOf.throw]
          rintro rfl
          simp [Transaction.blobHashes, hb]
      | _ =>
        simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          RawTransaction.plain.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl, hType, rfl⟩
        · exact fun h => h.1

/-- A frame submission succeeds exactly when inclusion and the run both succeed.

The result is the signature hash that the inclusion check computed. -/
theorem ChainView.checkSubmission_frame_eq_ok_iff {v : ChainView}
    -- The next block can hold its excess blob gas.
    {fits : v.nextExcessBlobGas < 2 ^ 64} {tx : FrameTransactions.FrameTransaction} {h : Hash32} :
    -- A successful check returns the hash of the frame transaction.
    v.checkSubmission fits (.frame tx) = .ok h ↔
      -- The sender, fees and gas pass the checks with no gas used before in the next block.
      ∃ inc out, checkFrameInclusion v.config.chainId (v.nextEnvironment fits)
          { execution := 0, state := 0, blob := 0 } v.submissionState tx = .ok inc ∧
        -- The frames run with the same fees and state that passed those checks.
        processFrameTransaction _ (v.nextEnvironment fits) inc.validation (inc.env tx) inc.fees
          (baseFeeOf (v.nextEnvironment fits)) (blobGasPriceOf (v.nextEnvironment fits))
          inc.state = .ok out ∧
        -- The result is the signature hash that the inclusion checks computed.
        inc.validation.signatureHash = h := by
  simp only [ChainView.checkSubmission, bind_ok_iff, mapError_ok_iff, discard_ok_iff,
    pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨inc, hi, _, ⟨out, hr⟩, hh⟩
    exact ⟨inc, out, hi, hr, hh⟩
  · rintro ⟨inc, out, hi, hr, hh⟩
    exact ⟨inc, hi, (), ⟨out, hr⟩, hh⟩

/-- Submission succeeds exactly when decoding, any sidecar and the local check all succeed. -/
theorem ChainView.sendRawTransaction_eq_ok_iff {v : ChainView} {bytes : ByteArray} {h : Hash32} :
    v.sendRawTransaction bytes = .ok h ↔
      ∃ raw, decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok raw ∧
        (∀ w, raw = .network w →
          validateNetwork v.kzgSetup (v.head.submissionFork v.config) w = .ok ()) ∧
        ∃ fits, v.checkSubmission fits raw.tx = .ok h := by
  unfold ChainView.sendRawTransaction
  simp only [bind_ok_iff, mapError_ok_iff]
  apply exists_congr
  intro raw
  apply and_congr_right
  intro _
  cases raw <;> by_cases fits : v.nextExcessBlobGas < 2 ^ 64 <;>
    simp [fits, bind_unit_ok_iff, mapError_ok_iff, throw, throwThe, MonadExceptOf.throw]

/-- The hash of an accepted submission is the hash of the transaction of its raw form.

That transaction leaves out the blobs, the commitments and the proofs of a network form. -/
theorem ChainView.sendRawTransaction_hash {v : ChainView} {bytes : ByteArray} {h : Hash32}
    (hok : v.sendRawTransaction bytes = .ok h) :
    ∃ raw, decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok raw ∧
      transactionHash raw.tx = .ok h := by
  obtain ⟨raw, hd, -, fits, hc⟩ := sendRawTransaction_eq_ok_iff.mp hok
  refine ⟨raw, hd, ?_⟩
  generalize raw.tx = tx at hc ⊢
  cases tx with
  | frame tx =>
    obtain ⟨inc, -, hi, -, rfl⟩ := checkSubmission_frame_eq_ok_iff.mp hc
    have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok hi).1
    exact transactionHash_frame_of_signatureHash (frameSignatureHash_of_validate valid)
  | _ =>
    obtain ⟨_, -, hh⟩ := bind_ok_iff.mp hc
    exact mapError_ok_iff.mp hh

/-- An accepted frame transaction has the sender's nonce at the head. -/
theorem ChainView.nonce_eq_of_sendRawTransaction_frame {v : ChainView} {bytes : ByteArray}
    {h : Hash32} {raw : RawTransaction} {tx : FrameTransactions.FrameTransaction}
    -- The submission succeeded.
    (hok : v.sendRawTransaction bytes = .ok h)
    -- Its bytes decode at the fork of the next block.
    (hd : decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok raw)
    -- The payload is a frame transaction, with or without a sidecar.
    (ht : raw.tx = .frame tx) :
    -- The sender has its nonce, with zero for an absent account.
    ((v.head.postState.getAccountOptional tx.sender).getD State.EMPTY_ACCOUNT).nonce =
      tx.nonce := by
  obtain ⟨r, hr, -, fits, hc⟩ := sendRawTransaction_eq_ok_iff.mp hok
  rw [hd, Except.ok.injEq] at hr
  rw [← hr, ht] at hc
  obtain ⟨_, _, hi, -⟩ := checkSubmission_frame_eq_ok_iff.mp hc
  have hn := (checkFrameNonce_eq_ok_iff _ _).mp (checkFrameInclusion_checkFrameNonce hi)
  refine UInt64.toNat_inj.mp ?_
  simpa [ChainView.submissionState, State.TransactionState.ofBlock,
    State.TransactionState.getAccount, State.TransactionState.getAccountOptional] using hn

/-- A network form is accepted only when its counts, its versioned hashes and its proofs pass. -/
theorem ChainView.validateNetwork_of_sendRawTransaction {v : ChainView} {bytes : ByteArray}
    {h : Hash32} {w : NetworkBlobTransaction} (hok : v.sendRawTransaction bytes = .ok h)
    (hd : decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok (.network w)) :
    validateNetwork v.kzgSetup (v.head.submissionFork v.config) w = .ok () := by
  obtain ⟨raw, hr, hv, -⟩ := sendRawTransaction_eq_ok_iff.mp hok
  exact hv w (Except.ok.inj (hr.symm.trans hd))

/-- A network form is accepted only when its KZG proofs verify. -/
theorem ChainView.proofsVerify_of_sendRawTransaction {v : ChainView} {bytes : ByteArray}
    {h : Hash32} {w : NetworkBlobTransaction} (hok : v.sendRawTransaction bytes = .ok h)
    (hd : decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok (.network w)) :
    proofsVerify v.kzgSetup (v.head.submissionFork v.config) w = .ok true :=
  ((validateNetwork_eq_ok_iff _ _ _).mp (validateNetwork_of_sendRawTransaction hok hd)).2.2.2

/-- An accepted submission of a type other than 3 and 6 has the Keccak-256 hash of its bytes.

A frame transaction, of type 6, uses its canonical signature hash. -/
theorem ChainView.sendRawTransaction_keccak {v : ChainView} {bytes : ByteArray} {h : Hash32}
    (hok : v.sendRawTransaction bytes = .ok h) (hType : bytes.data[0]? ≠ some 3)
    (hFrame : bytes.data[0]? ≠ some FrameTransactions.FRAME_TX_TYPE) :
    h = keccak256 bytes := by
  obtain ⟨raw, hd, hh⟩ := ChainView.sendRawTransaction_hash hok
  cases raw with
  | network w =>
    have hn := (decodeRawTransaction_eq_ok_iff _ _ _).mp hd
    have h0 := getElem?_zero_of_decodeNetwork hn
    cases hw : w.tx with
    | blob b => simp [hw, BlobCarrier.type] at h0; exact absurd h0 hType
    | frame f =>
      simp only [hw, BlobCarrier.type] at h0
      exact absurd h0 hFrame
  | plain t =>
    have hdt := ((decodeRawTransaction_eq_ok_iff _ _ _).mp hd).1
    have he := (encodeTransaction_of_decodeTransaction hdt).1
    cases t with
    | frame f =>
      -- The bytes of a frame transaction start with its type.
      simp only [encodeTransaction, map_ok_iff] at he
      obtain ⟨payload, -, rfl⟩ := he
      refine absurd ?_ hFrame
      simp only [typedBytes, ByteArray.data_append]
      rw [Array.getElem?_append_left (by simp)]
      rfl
    | _ =>
      simp only [RawTransaction.tx, transactionHash, he] at hh
      cases hh
      rfl

/-- The method answers `eth_sendRawTransaction` with the transaction hash on success. -/
theorem ChainView.dispatchMethod_sendRawTransaction (v : ChainView) (j : Lean.Json) :
    v.dispatchMethod "eth_sendRawTransaction" [j] =
      (ChainView.readParam (Serialization.JsonRpc.bytes "transaction") j >>= fun b =>
        hash32Json <$> v.sendRawTransaction b) := rfl

/-- The next block in which a transaction is checked has the base fee that the header rule gives.

That holds from London, and the base fee is 0 before. -/
theorem ChainView.baseFeeOf_nextEnvironment (v : ChainView)
    (fits : v.nextExcessBlobGas < 2 ^ 64) :
    baseFeeOf (v.nextEnvironment fits) =
      if .london ≤ v.head.submissionFork v.config then
        Blocks.expectedBaseFeeAcross v.head.block.header
      else 0 := by
  unfold baseFeeOf
  split <;> simp_all [ChainView.nextEnvironment]

/-- When both agree on London, the next block has the base fee that `eth_baseFee` returns. -/
theorem ChainView.baseFeeOf_nextEnvironment_eq_baseFee (v : ChainView)
    (fits : v.nextExcessBlobGas < 2 ^ 64)
    (agree : .london ≤ v.head.submissionFork v.config ↔ .london ≤ v.head.feeHistoryFork v.config) :
    baseFeeOf (v.nextEnvironment fits) = v.baseFee := by
  rw [ChainView.baseFeeOf_nextEnvironment]
  by_cases h : .london ≤ v.head.submissionFork v.config
  · simp [h, ChainView.baseFee, BlockRecord.nextBaseFee, agree.mp h]
  · simp [h, ChainView.baseFee, BlockRecord.nextBaseFee, mt agree.mpr h]

/-- The sender has at least the nonce of the transaction in the state of the future nonce.

The nonce of the transaction must be below the greatest nonce, which the state leaves alone. -/
theorem withFutureNonce_nonce (state : State.TransactionState) (sender : Address)
    (tx : Transaction)
    -- The nonce of the transaction is below the greatest nonce of EIP-2681.
    (below : tx.nonce.toNat < State.MAX_NONCE.toNat) :
    -- So the nonce of the transaction is never above that of the sender.
    tx.nonce.toNat ≤ ((withFutureNonce state sender tx).getAccount sender).nonce.toNat := by
  unfold withFutureNonce
  dsimp only
  split
  · rename_i hlt
    have hmax := hlt.2
    rw [State.MAX_NONCE_toNat] at hmax
    simp [State.TransactionState.getAccount,
      State.TransactionState.getAccountOptional_setAccount_self]
    omega
  · rename_i hnot
    omega

/-- Each code that names the condition of a failed check is in a group that the method lists.

It lies in the range of that group. -/
theorem rpcCode_mem {e : InclusionError} {c : ErrorCode} (h : rpcCode e = some c) :
    ∃ g ∈ submitErrorGroups, c ∈ g.errors ∧
      ∃ r, g.range = some r ∧ r.1 ≤ c.code ∧ c.code ≤ r.2 := by
  have hc : c ∈ [intrinsicGasTooLow, gasLimitAboveBlock, priorityFeeAboveCap, invalidSender,
      feeCapBelowBaseFee, nonceTooLow, nonceTooHigh, insufficientFunds] := by
    unfold rpcCode at h
    split at h <;> first | (cases h; simp; done) | cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Two failed checks with the same code are of the same kind. -/
theorem rpcCode_injective {e₁ e₂ : InclusionError} {c₁ c₂ : ErrorCode}
    (h₁ : rpcCode e₁ = some c₁) (h₂ : rpcCode e₂ = some c₂) (hc : c₁.code = c₂.code) :
    e₁.code = e₂.code := by
  unfold rpcCode at h₁ h₂
  split at h₁ <;> split at h₂ <;> cases h₁ <;> cases h₂
  all_goals first | rfl | (exfalso; revert hc; decide +kernel)

end EthLib.Execution.Rpc
